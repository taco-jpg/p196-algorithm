#!/usr/bin/env python3
"""Restore exact inherited Lean inputs. Offline; no Lean, checker or subprocess."""
from pathlib import Path, PurePosixPath
from contextlib import ExitStack
import argparse
import hashlib
import json
import os
import shutil
import stat
import tarfile
import zipfile

PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
EXPECTED_EIGHT = {PREFIX + n for n in [
    'SavedRup20040_20103Local37', 'SignedRenaming', 'SavedRupDirect19853',
    'SavedRupDirect19857', 'SavedRupDirect19863', 'SavedRupDirect19864',
    'SavedRupDirect19871', 'SavedRupDirect19873']}
CHUNK = 1048576
FLOOR = 67108864

def require(ok, message):
    if not ok:
        raise ValueError(message)

def stable_stamp(s):
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)

def safe_name(name, allow_root=False):
    require(isinstance(name, str) and '\x00' not in name and '\\' not in name, 'Unsafe member name')
    while name.startswith('./'):
        name = name[2:]
    name = name.rstrip('/')
    if name in ['', '.'] and allow_root:
        return ''
    require(name and not name.startswith('/'), 'Absolute or empty member name')
    require(all(p not in ['', '.', '..'] for p in name.split('/')), 'Noncanonical member path')
    require(str(PurePosixPath(name)) == name, 'Member path normalization changed')
    return name

def exact_regular(path):
    s = path.lstat()
    require(stat.S_ISREG(s.st_mode), 'Expected regular file: ' + str(path))
    require(path.resolve() == path, 'Symlink in input file path: ' + str(path))
    return s

def hash_regular(path, expected_sha, expected_bytes=None, git_blob=None):
    before = exact_regular(path)
    if expected_bytes is not None:
        require(before.st_size == expected_bytes, 'Byte count mismatch: ' + str(path))
    sha = hashlib.sha256()
    git = hashlib.sha1(('blob ' + str(before.st_size) + '\0').encode()) if git_blob else None
    count = 0
    with path.open('rb') as source:
        require(stable_stamp(os.fstat(source.fileno())) == stable_stamp(before), 'Input changed before hashing')
        while True:
            data = source.read(CHUNK)
            if not data:
                break
            count += len(data)
            sha.update(data)
            if git is not None:
                git.update(data)
        require(stable_stamp(os.fstat(source.fileno())) == stable_stamp(before), 'Input changed while hashing')
    require(stable_stamp(path.lstat()) == stable_stamp(before), 'Input identity changed while hashing')
    require(count == before.st_size and sha.hexdigest() == expected_sha, 'SHA256 mismatch: ' + str(path))
    if git is not None:
        require(git.hexdigest() == git_blob, 'Git blob mismatch: ' + str(path))
    return {'bytes': count, 'sha256': sha.hexdigest()}

def ensure_free(parent, need=0):
    require(shutil.disk_usage(parent).free >= FLOOR + need, '64MiB free-space floor would be crossed')

def validate_plan(plan):
    require(plan['schema'] == 'p196-resumed836-exact-eight-restoration-plan-v1', 'Wrong plan schema')
    require(plan['new_theorem_acceptance'] is False and plan['network_access_by_restorer'] is False, 'Wrong plan scope')
    require(plan['additional_pair_count'] == 8 and plan['complete_namespace_pair_count'] == 107, 'Wrong module counts')
    rows = plan['additional_accepted_pairs']
    require({r['module'] for r in rows} == EXPECTED_EIGHT and len(rows) == 8, 'Unexpected added module')
    base = plan['baseline']['source_object_pairs']
    require(len(base) == 99 and len({r['module'] for r in base}) == 99, 'Wrong frozen99 inventory')
    require(not (EXPECTED_EIGHT & {r['module'] for r in base}), 'Added module duplicates frozen99')
    namespace = EXPECTED_EIGHT | {r['module'] for r in base}
    for r in rows:
        require(all(not m.startswith('P196.') or m in namespace for m in r['imports']), 'Missing imported dependency')
    payloads = plan['selected_source_object_members'] + plan['selected_original_evidence_members']
    require(len(payloads) == 65 and len(plan['selected_source_object_members']) == 16, 'Wrong selected member count')
    require(len({r['output_member'] for r in payloads}) == 65, 'Duplicate output member')
    require(len({(r['carrier'], r['archive_member']) for r in payloads}) == 65, 'Duplicate selected archive member')
    require(set(plan['carriers']) == {'checkpoint_v2', 'accepted_local37_artifact'}, 'Unexpected carrier')
    for r in payloads:
        safe_name(r['archive_member'])
        safe_name(r['output_member'])
        require(r['module'] in EXPECTED_EIGHT, 'Unowned module payload')
        require(len(r['sha256']) == 64 and all(c in '0123456789abcdef' for c in r['sha256']), 'Bad member hash')
        if r['role'] in ['source', 'object']:
            require(isinstance(r['bytes'], int) and r['bytes'] > 0, 'Missing exact source/object byte pin')
            suffix = '.lean' if r['role'] == 'source' else '.olean'
            require(r['output_member'] == 'lean/' + r['module'].replace('.', '/') + suffix, 'Wrong module output path')
        else:
            require(r['output_member'].startswith('evidence/'), 'Evidence escaped evidence directory')
            require(r['bytes'] is not None or r.get('maximum_bytes') == CHUNK, 'Unbounded receipt length')
    require(not ({r['module'] for r in plan['pending_targets_excluded_from_accepted_namespace']} & namespace), 'Pending target treated as accepted')
    return payloads

class TarCarrier:
    def __init__(self, path, stack):
        self.archive = stack.enter_context(tarfile.open(path, mode='r:gz'))
        self.members = {}
        self.order = {}
        for index, m in enumerate(self.archive.getmembers()):
            name = safe_name(m.name, allow_root=True)
            if name == '' and m.isdir():
                continue
            require(name not in self.members, 'Duplicate TAR member: ' + name)
            require(m.isfile() or m.isdir() or m.islnk(), 'Unsupported TAR member type: ' + name)
            self.members[name] = m
            self.order[name] = index

    def regular_member(self, name):
        seen = set()
        while True:
            require(name in self.members and name not in seen, 'Missing or cyclic TAR member')
            seen.add(name)
            m = self.members[name]
            if m.isfile():
                return m
            require(m.islnk(), 'Selected TAR member is not regular')
            target = safe_name(m.linkname)
            require(target in self.order and self.order[target] < self.order[name], 'TAR hardlink must reference an earlier internal member')
            name = target

    def size(self, name):
        return self.regular_member(name).size

    def open(self, name):
        result = self.archive.extractfile(self.regular_member(name))
        require(result is not None, 'Missing TAR payload stream')
        return result

class ZipCarrier:
    def __init__(self, path, stack):
        self.archive = stack.enter_context(zipfile.ZipFile(path, mode='r'))
        self.members = {}
        for m in self.archive.infolist():
            name = safe_name(m.filename, allow_root=True)
            if name == '' and m.is_dir():
                continue
            require(name not in self.members, 'Duplicate ZIP member: ' + name)
            mode = (m.external_attr >> 16) & 0xffff
            require(not stat.S_ISLNK(mode), 'ZIP symlink rejected')
            require(m.is_dir() or stat.S_IFMT(mode) in [0, stat.S_IFREG], 'Unsupported ZIP member type')
            require(not (m.flag_bits & 1), 'Encrypted ZIP member rejected')
            self.members[name] = m

    def size(self, name):
        require(name in self.members and not self.members[name].is_dir(), 'Missing regular ZIP member: ' + name)
        return self.members[name].file_size

    def open(self, name):
        self.size(name)
        return self.archive.open(self.members[name], mode='r')

def restore_member(carrier, row, output):
    expected_size = carrier.size(row['archive_member'])
    if row['bytes'] is not None:
        require(expected_size == row['bytes'], 'Selected member byte count mismatch')
    else:
        require(0 < expected_size <= row['maximum_bytes'], 'Receipt size exceeds exact bounded contract')
    ensure_free(output, expected_size + CHUNK)
    dest = output / row['output_member']
    dest.parent.mkdir(parents=True, exist_ok=True)
    require(not dest.exists(), 'Output member already exists')
    temporary = dest.with_name(dest.name + '.partial')
    digest = hashlib.sha256()
    count = 0
    with carrier.open(row['archive_member']) as source, temporary.open('xb') as sink:
        while True:
            data = source.read(CHUNK)
            if not data:
                break
            count += len(data)
            require(count <= expected_size, 'Member stream exceeds declared size')
            ensure_free(output, len(data))
            sink.write(data)
            digest.update(data)
        sink.flush()
        os.fsync(sink.fileno())
    require(count == expected_size and digest.hexdigest() == row['sha256'], 'Selected member content hash mismatch')
    temporary.rename(dest)
    return {'output_member': row['output_member'], 'carrier': row['carrier'],
            'archive_member': row['archive_member'], 'bytes': count, 'sha256': digest.hexdigest()}

def check_known_receipts(output, plan):
    by_module = {r['module']: r for r in plan['additional_accepted_pairs']}
    results = []
    for module in sorted(EXPECTED_EIGHT):
        short = module.rsplit('.', 1)[1]
        if short.startswith('SavedRupDirect'):
            for stage in ['compile', 'replay', 'audit']:
                p = output / 'evidence/dependency_evidence' / short / stage / (stage + '.json')
                r = json.loads(p.read_text())
                require(r['module'] == module and r['stage'] == stage and r['status'] == 'PASSED' and r['returncode'] == 0, 'Original stage receipt scope/status mismatch')
                require(r['source_sha256'] == by_module[module]['source']['sha256'] and r['object_sha256'] == by_module[module]['object']['sha256'], 'Original receipt identity mismatch')
                require(hashlib.sha256(p.with_suffix('.log').read_bytes()).hexdigest() == r['log_sha256'], 'Original receipt/log mismatch')
                results.append({'module': module, 'stage': stage, 'mode': 'EXACT_EXISTING_RECEIPT_AND_LOG_READ', 'recorded_status': r['status']})
        elif short == 'SignedRenaming':
            p = output / 'evidence/dependency_evidence/SignedRenaming/official/receipt.json'
            r = json.loads(p.read_text())
            require(r['status'] == 'PASS' and r['before'] == r['after'] and r['source_recompile'] is False, 'SignedRenaming original official receipt mismatch')
            require(r['before'][module]['source'] == by_module[module]['source']['sha256'] and r['before'][module]['object'] == by_module[module]['object']['sha256'], 'SignedRenaming source/object mismatch')
            require(all(x['returncode'] == 0 for x in r['steps']), 'SignedRenaming original stage failed')
            results.append({'module': module, 'mode': 'ORIGINAL_OFFICIAL_RECEIPT_READ_COMPILE_RECEIPT_RETAINED_BY_EXACT_HASH', 'recorded_status': r['status']})
        else:
            p = output / 'evidence/Local37/gate/receipt.json'
            r = json.loads(p.read_text())
            require(isinstance(r, dict), 'Original Local37 receipt must be a JSON object')
            results.append({'module': module, 'mode': 'ORIGINAL_OWNER_EVENT1668_RECEIPT_RETAINED_BY_EXACT_HASH',
                            'raw_receipt_keys': sorted(r),
                            'qualification': 'Acceptance is inherited from the exact original receipt and primary original stage records; no provider-wide status or new native gate is inferred.'})
    return results

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--plan', type=Path, required=True)
    ap.add_argument('--plan-sha256', required=True)
    ap.add_argument('--check-plan-only', action='store_true')
    ap.add_argument('--baseline-input-root', type=Path)
    ap.add_argument('--checkpoint-archive', type=Path)
    ap.add_argument('--local37-artifact', type=Path)
    ap.add_argument('--output-root', type=Path)
    args = ap.parse_args()
    plan_path = args.plan.resolve(strict=True)
    hash_regular(plan_path, args.plan_sha256)
    plan = json.loads(plan_path.read_text())
    payloads = validate_plan(plan)
    if args.check_plan_only:
        print(json.dumps({'status': 'PLAN_STRUCTURE_CHECKED_NO_RESTORATION', 'plan_sha256': args.plan_sha256,
                          'additional_pairs': 8, 'selected_members': 65, 'baseline_pairs': 99,
                          'native_invocations': 0, 'new_acceptance': False}, indent=2))
        return
    require(all(x is not None for x in [args.baseline_input_root, args.checkpoint_archive, args.local37_artifact, args.output_root]), 'All restoration paths are required')
    baseline_root = args.baseline_input_root.resolve(strict=True)
    output = args.output_root.absolute()
    require(output.parent.resolve(strict=True) == output.parent, 'Output parent contains a symlink')
    require(not output.exists() and not output.is_symlink(), 'Output directory must be new')
    require(output.parent.stat().st_dev == baseline_root.stat().st_dev, 'Baseline and output must share a filesystem for inherited hardlinks')
    carrier_paths = {'checkpoint_v2': args.checkpoint_archive.resolve(strict=True),
                     'accepted_local37_artifact': args.local37_artifact.resolve(strict=True)}
    for key, path in carrier_paths.items():
        spec = plan['carriers'][key]
        hash_regular(path, spec['sha256'], spec['bytes'], spec.get('git_blob'))
    base = plan['baseline']
    old_map_path = baseline_root / base['original_map_member']
    packet_path = baseline_root / base['original_packet_manifest_member']
    hash_regular(old_map_path, base['original_map_sha256'])
    hash_regular(packet_path, base['original_packet_manifest_sha256'])
    original_map = json.loads(old_map_path.read_text())['expected_imports']
    require(len(original_map) == 99, 'Original map does not contain exactly99 entries')
    for pair in base['source_object_pairs']:
        require(pair['module'] in original_map, 'Module missing from original99 map')
        for kind in ['source', 'object']:
            row = pair[kind]
            require(original_map[pair['module']][kind + '_sha256'] == row['sha256'], 'Original99 map changed')
            hash_regular(baseline_root / row['input_member'], row['sha256'], row['bytes'])
    with ExitStack() as stack:
        carriers = {'checkpoint_v2': TarCarrier(carrier_paths['checkpoint_v2'], stack),
                    'accepted_local37_artifact': ZipCarrier(carrier_paths['accepted_local37_artifact'], stack)}
        expected_output_bytes = 4 * CHUNK
        for row in payloads:
            size = carriers[row['carrier']].size(row['archive_member'])
            require(size == row['bytes'] if row['bytes'] is not None else 0 < size <= row['maximum_bytes'], 'Selected member length differs from plan')
            expected_output_bytes += size
        ensure_free(output.parent, expected_output_bytes)
        output.mkdir()
        try:
            materialized = []
            for row in payloads:
                materialized.append(restore_member(carriers[row['carrier']], row, output))
            receipt_review = check_known_receipts(output, plan)
            for pair in base['source_object_pairs']:
                for kind in ['source', 'object']:
                    row = pair[kind]
                    source = baseline_root / row['input_member']
                    dest = output / row['output_member']
                    exact_regular(source)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    require(not dest.exists(), 'Baseline output conflicts with selected additions')
                    ensure_free(output, CHUNK)
                    os.link(source, dest, follow_symlinks=False)
                    hash_regular(dest, row['sha256'], row['bytes'])
            expected_map = dict(original_map)
            for pair in plan['additional_accepted_pairs']:
                expected_map[pair['module']] = {kind + '_sha256': pair[kind]['sha256'] for kind in ['source', 'object']}
            require(len(expected_map) == 107, 'Complete namespace count differs from107')
            for pair in base['source_object_pairs']:
                for kind in ['source', 'object']:
                    row = pair[kind]
                    hash_regular(baseline_root / row['input_member'], row['sha256'], row['bytes'])
            for pair in base['source_object_pairs'] + plan['additional_accepted_pairs']:
                for kind in ['source', 'object']:
                    row = pair[kind]
                    hash_regular(output / row['output_member'], row['sha256'], row['bytes'])
            for key, path in carrier_paths.items():
                spec = plan['carriers'][key]
                hash_regular(path, spec['sha256'], spec['bytes'], spec.get('git_blob'))
            meta = output / 'provenance'
            meta.mkdir()
            ensure_free(output, 2 * CHUNK)
            for source, name in [(old_map_path, 'original99_map.json'), (packet_path, 'original_packet_manifest.json'), (plan_path, 'restoration_plan.json')]:
                with source.open('rb') as inp, (meta / name).open('xb') as out:
                    shutil.copyfileobj(inp, out, CHUNK)
            hash_regular(meta / 'original99_map.json', base['original_map_sha256'])
            hash_regular(meta / 'original_packet_manifest.json', base['original_packet_manifest_sha256'])
            hash_regular(meta / 'restoration_plan.json', args.plan_sha256)
            (meta / 'expected_imports107.json').write_text(json.dumps(expected_map, indent=2) + '\n')
            result = {'schema': 'p196-resumed836-eight-restoration-result-v1',
                      'status': 'RESTORED_INHERITED_INPUTS_NO_NEW_ACCEPTANCE',
                      'plan_sha256': args.plan_sha256, 'original99_map_sha256': base['original_map_sha256'],
                      'unchanged_baseline_pairs': 99, 'restored_additional_accepted_pairs': 8,
                      'first_namespace_pairs': 107, 'lean_root': str(output / 'lean'),
                      'materialized_members': materialized, 'original_receipt_review': receipt_review,
                      'all_source_object_pins_verified': True, 'baseline_sources_objects_unchanged': True,
                      'native_invocations': 0, 'new_theorem_acceptance': False, 'network_requests': 0,
                      'target_objects_generated': 0, 'trace_or_acceptance_ledger_fabrication': False}
            (output / 'RESTORATION_RESULT.json').write_text(json.dumps(result, indent=2) + '\n')
            print(json.dumps({'status': result['status'], 'result': str(output / 'RESTORATION_RESULT.json'),
                              'lean_root': result['lean_root'], 'new_acceptance': False}, indent=2))
        except BaseException as exc:
            failure = {'status': 'RESTORATION_FAILED_NO_ACCEPTANCE', 'error_type': type(exc).__name__,
                       'error': str(exc), 'plan_sha256': args.plan_sha256, 'native_invocations': 0,
                       'qualification': 'Owned partial output retained; no original baseline files were edited.'}
            with (output / 'RESTORATION_FAILED.json').open('x') as file:
                file.write(json.dumps(failure, indent=2) + '\n')
            raise

if __name__ == '__main__':
    main()
