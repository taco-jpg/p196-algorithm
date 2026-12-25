#!/usr/bin/env python3
"""Observe ten exact historical cache pairs; never establish proof acceptance."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import stat
import sys
import time

SCHEMA = 'p196-fixed-ten-pair-diagnostic-result-v1'
PACKET_REL = 'research/ci/serotine5_rank_certificate/padded_pair_diagnostic'
OLD_PACKET_REL = 'research/ci/serotine5_rank_certificate/padded_cache_export'
OLD_INPUTS_SHA = '2f27ab894fd59445b5704df240fc5fc5c5d8362f20f4b6d8a01261dd7e2508aa'
OLD_EXPORTER_SHA = 'c2f25ad5c19de87ddf57a67462c929fc0fbaa6ffdfbb8ac1e7954743433bed48'
OLD_EXPORTER_BYTES = 18631
TOOLCHAIN = 'leanprover/lean4:v4.19.0'
CACHE_KEY = 'lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-60f846f71b8d872c2ae59fbd8968ee9ae3860442-51680675507-1'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
LEDGER_REL = 'lean/.lake/kernel-replay-ok.json'
MODULES = (
    'P196.Drafts.Agent1CeilhalfVerification.PalindromeDigits',
    'P196.X07GuardBridge.Digits',
    'P196.Drafts.Agent108ModularAutonomy.AutonomyDefs',
    'P196.Drafts.Agent108ModularAutonomy.LeadingWitness',
    'P196.X07GuardBridge.Padding',
    'P196.X07GuardBridge.Basic',
    'P196.X07GuardBridge.Guard',
    'P196.X07GuardBridge.Complement',
    'P196.X07GuardBridge.Exit',
    'P196.PaperX07Rigidity.Padded',
)
LIMITS = {
    'max_cache_file_bytes': 128 << 20, 'max_ledger_bytes': 8 << 20,
    'max_total_cache_read_bytes': 512 << 20,
    'max_elapsed_cache_read_seconds': 180,
    'max_address_space_bytes': 2 << 30, 'max_cpu_seconds': 240,
}
OBSERVATION_COMPLETE = {'PRESENT_STABLE', 'MISSING'}
NO_ACCEPTANCE = {
    'accepted_transport': False, 'accepted_modules': {},
    'new_proof_acceptance': False, 'new_mathematical_credit': False,
    'proof_invocations': 0, 'compiler_invocations': 0, 'checker_invocations': 0,
    'old_exporter_main_called': False, 'cache_save_calls': 0,
    'cache_or_ledger_write_calls': 0, 'cache_records_fabricated': False,
    'object_only_key_comparisons': 0, 'fallback_cache_attempts': 0,
}

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()

def safe_rel(name):
    need(isinstance(name, str), 'Relative path is not a string')
    rel = PurePosixPath(name)
    need(name and rel.parts and not rel.is_absolute() and '..' not in rel.parts and
         '.' not in rel.parts and str(rel) == name, 'Unsafe relative path')
    return rel

def frozen_bytes(root, pin):
    rel = safe_rel(pin['path'])
    root = Path(root)
    need(root.is_dir() and not root.is_symlink(), 'Invalid frozen root')
    p = root
    for part in rel.parts:
        p = p / part
        need(not p.is_symlink(), 'Frozen input symlink')
    need(p.is_file() and stat.S_ISREG(p.stat().st_mode), 'Missing frozen input')
    need(0 <= p.stat().st_size <= (128 << 20), 'Frozen input exceeds bound')
    raw = p.read_bytes()
    need(len(raw) == pin['bytes'] and sha(raw) == pin['sha256'],
         'Frozen input identity changed: ' + str(rel))
    return raw

def stat_identity(info):
    return {'device': info.st_dev, 'inode': info.st_ino, 'mode': info.st_mode,
            'bytes': info.st_size, 'mtime_ns': info.st_mtime_ns,
            'ctime_ns': info.st_ctime_ns}

class EvidenceWriter:
    def __init__(self, root):
        self.root, self.files = root, {}
        root.mkdir(parents=True, exist_ok=False)
        self.index()

    def index(self):
        raw = json_bytes({'schema': 1, 'files': self.files})
        temporary = self.root / 'artifact_files.json.tmp'
        need(not temporary.exists() and not temporary.is_symlink(),
             'Unexpected pending artifact index')
        with temporary.open('xb') as stream:
            stream.write(raw)
        temporary.replace(self.root / 'artifact_files.json')

    def put(self, name, raw):
        rel = safe_rel(name)
        need(name not in ('artifact_files.json', 'artifact_files.json.tmp'),
             'Reserved artifact name')
        p = self.root.joinpath(*rel.parts)
        p.parent.mkdir(parents=True, exist_ok=True)
        for parent in p.parents:
            if parent == self.root.parent:
                break
            need(not parent.is_symlink(), 'Output parent symlink')
        with p.open('xb') as stream:
            stream.write(raw)
        pin = {'path': name, 'bytes': len(raw), 'sha256': sha(raw)}
        self.files[name] = {'bytes': pin['bytes'], 'sha256': pin['sha256']}
        self.index()
        return pin

class FixedReader:
    """No listing or cache mutation: only supplied fixed relative names."""
    def __init__(self, workspace):
        self.root = Path(workspace)
        self.started, self.total_bytes, self.attempts = time.monotonic(), 0, []

    def available(self):
        return (time.monotonic() - self.started <=
                LIMITS['max_elapsed_cache_read_seconds'] and
                self.total_bytes <= LIMITS['max_total_cache_read_bytes'])

    def read(self, relative, maximum):
        rel = safe_rel(relative)
        record = {'path': relative, 'status': None, 'bytes': None,
                  'sha256': None, 'before': None, 'after': None,
                  'path_after': None, 'error': None}
        if not self.available():
            record['status'] = 'NOT_VISITED_BUDGET_EXHAUSTED'
            return record, None
        self.attempts.append(relative)
        fds, raw = [], None
        try:
            flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
            parent = os.open(self.root, flags)
            fds.append(parent)
            for part in rel.parts[:-1]:
                parent = os.open(part, flags, dir_fd=parent)
                fds.append(parent)
            descriptor = os.open(rel.parts[-1],
                                 os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK,
                                 dir_fd=parent)
            fds.append(descriptor)
            first = os.fstat(descriptor)
            record['before'] = stat_identity(first)
            need(stat.S_ISREG(first.st_mode), 'Observed path is not regular')
            if not 0 <= first.st_size <= maximum:
                record['status'] = 'FILE_SIZE_LIMIT'
                return record, None
            if self.total_bytes + first.st_size > LIMITS['max_total_cache_read_bytes']:
                record['status'] = 'NOT_VISITED_BUDGET_EXHAUSTED'
                return record, None
            blocks, count = [], 0
            while count < first.st_size:
                if not self.available():
                    record['status'] = 'READ_BUDGET_EXHAUSTED'
                    return record, None
                block = os.read(descriptor, min(1 << 20, first.st_size - count))
                if not block:
                    break
                blocks.append(block)
                count += len(block)
                self.total_bytes += len(block)
                if count > maximum or self.total_bytes > LIMITS['max_total_cache_read_bytes']:
                    record['status'] = 'READ_BUDGET_EXHAUSTED'
                    return record, None
            raw = b''.join(blocks)
            last = os.fstat(descriptor)
            named = os.stat(rel.parts[-1], dir_fd=parent, follow_symlinks=False)
            record.update(bytes=len(raw), sha256=sha(raw),
                          after=stat_identity(last), path_after=stat_identity(named))
            root_link = os.stat(self.root, follow_symlinks=False)
            root_open = os.fstat(fds[0])
            ancestors_stable = ((root_link.st_dev, root_link.st_ino, stat.S_IFMT(root_link.st_mode)) ==
                                (root_open.st_dev, root_open.st_ino, stat.S_IFMT(root_open.st_mode)))
            for position, part in enumerate(rel.parts[:-1], 1):
                linked = os.stat(part, dir_fd=fds[position - 1], follow_symlinks=False)
                opened = os.fstat(fds[position])
                ancestors_stable = (ancestors_stable and
                    (linked.st_dev, linked.st_ino, stat.S_IFMT(linked.st_mode)) ==
                    (opened.st_dev, opened.st_ino, stat.S_IFMT(opened.st_mode)))
            record['ancestor_paths_unchanged'] = ancestors_stable
            stable = (record['before'] == record['after'] ==
                      record['path_after'] and len(raw) == first.st_size and
                      ancestors_stable and self.available())
            record['status'] = 'PRESENT_STABLE' if stable else 'UNSTABLE_FILE'
            return record, raw
        except FileNotFoundError as exc:
            record['status'] = 'MISSING' if record['before'] is None else 'UNSTABLE_FILE'
            record['error'] = {'type': type(exc).__name__, 'message': str(exc)}
            return record, raw
        except Exception as exc:
            record['status'] = 'UNSAFE_OR_UNREADABLE'
            record['error'] = {'type': type(exc).__name__, 'message': str(exc)}
            return record, raw
        finally:
            for descriptor in reversed(fds):
                os.close(descriptor)

def load_original_packet(old_root):
    """Reuse the immutable module body and its existing pure check_packet."""
    old_raw = frozen_bytes(old_root, {
        'path': 'export_cache.py', 'bytes': OLD_EXPORTER_BYTES,
        'sha256': OLD_EXPORTER_SHA})
    path = old_root / 'export_cache.py'
    specification = importlib.util.spec_from_file_location(
        'p196_original_pure_packet_loader', path)
    module = importlib.util.module_from_spec(specification)
    # Execute already-hashed Python bytes under a non-main module name.
    # The old copy procedure is never invoked; no .pyc file is written.
    exec(compile(old_raw, str(path), 'exec'), module.__dict__)
    plan, report, report_raw = module.check_packet(old_root, OLD_INPUTS_SHA)
    return module, plan, report, report_raw, old_raw

def preserve_original_inputs(writer, old_root, loader, plan, report_raw, old_raw):
    pins = {'inputs.json': {
        'path': 'inputs.json', 'bytes': 10490, 'sha256': OLD_INPUTS_SHA}}
    for pin in plan['control_files'].values():
        pins[pin['path']] = pin
    for key in ('report', 'original_verifier', 'toolchain_file'):
        pin = plan[key]
        pins[pin['path']] = pin
    for origin_key in ('original_cache_origin', 'transport_cache_origin'):
        for value in plan[origin_key].values():
            if isinstance(value, dict) and {'path', 'bytes', 'sha256'} <= set(value):
                pins[value['path']] = value
    for pin in plan['modules'].values():
        pins[pin['source_path']] = {
            'path': pin['source_path'], 'bytes': pin['source_bytes'],
            'sha256': pin['source_sha256']}
    saved = {}
    for name, pin in sorted(pins.items()):
        if name == plan['report']['path']:
            raw = report_raw
        elif name == 'export_cache.py':
            raw = old_raw
        else:
            raw = loader.read_pin(old_root, pin)
        saved[name] = writer.put('original_packet/' + name, raw)
    return saved

def ledger_lookup(ledger, module, expected):
    if not isinstance(ledger, dict):
        return {'status': 'LEDGER_UNAVAILABLE', 'value': None}
    if module not in ledger:
        return {'status': 'LEDGER_ABSENT', 'value': None}
    value = ledger[module]
    if isinstance(value, str) and len(value) <= 256:
        retained = value
    else:
        encoded = json_bytes(value)
        retained = {'json_type': type(value).__name__,
                    'json_bytes': len(encoded), 'json_sha256': sha(encoded)}
    return {'status': 'LEDGER_MATCH' if value == expected else 'LEDGER_DIFFERENT',
            'value': retained}

def pair_status(object_record, trace_record):
    a, b = object_record['status'], trace_record['status']
    if a == b == 'MISSING':
        return 'MISSING_OBJECT_AND_TRACE'
    if b == 'MISSING':
        return 'MISSING_TRACE'
    if a == 'MISSING':
        return 'MISSING_OBJECT'
    if a != 'PRESENT_STABLE' or b != 'PRESENT_STABLE':
        return 'PAIR_UNSAFE_UNSTABLE_OR_INCOMPLETE'
    return None

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--packet', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--expected-inputs-sha', required=True)
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS['max_address_space_bytes'],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS['max_cpu_seconds'],) * 2)
    resource.setrlimit(resource.RLIMIT_FSIZE, (512 << 20,) * 2)
    workspace = Path(os.environ['GITHUB_WORKSPACE'])
    temporary_root = Path(os.environ['RUNNER_TEMP'])
    need(workspace.resolve(strict=True) == workspace and not workspace.is_symlink(),
         'Workspace is not a real absolute directory')
    need(temporary_root.resolve(strict=True) == temporary_root and
         not temporary_root.is_symlink(), 'Invalid runner temporary directory')
    run, attempt = os.environ['GITHUB_RUN_ID'], os.environ['GITHUB_RUN_ATTEMPT']
    need(run.isdigit() and attempt.isdigit(), 'Invalid workflow run identity')
    out = Path(args.output)
    need(out == temporary_root / ('serotine5-fixed-ten-pair-diagnostic-' +
                                 run + '-' + attempt), 'Unexpected output location')
    writer = EvidenceWriter(out)
    result = {
        'schema': SCHEMA, 'status': 'DIAGNOSTIC_NOT_COMPLETED',
        'workflow_commit': os.environ.get('GITHUB_SHA'),
        'workflow_run': run, 'workflow_attempt': attempt,
        'repository': os.environ.get('GITHUB_REPOSITORY'),
        'workflow_ref': os.environ.get('GITHUB_REF'),
        'inputs_sha256': args.expected_inputs_sha,
        'expected_cache_key': CACHE_KEY, 'expected_module_count': 10,
        'expected_pair_file_count': 20,
        'limits': LIMITS, 'module_order': list(MODULES),
        'observations': {}, 'matching_pair_count': 0,
        'cache_restore': {
            'restore_outcome': os.environ.get('P196_RESTORE_OUTCOME'),
            'cache_hit': os.environ.get('P196_CACHE_HIT'),
            'primary_key': os.environ.get('P196_CACHE_PRIMARY_KEY'),
            'matched_key': os.environ.get('P196_CACHE_MATCHED_KEY')},
        'ledger_before': None, 'ledger_after': None,
        'ledger_unchanged': None, 'errors': [],
        **NO_ACCEPTANCE,
    }
    reader = None
    try:
        need(result['repository'] == 'taco-jpg/p196-algorithm' and
             result['workflow_ref'] == 'refs/heads/research/serotine5-rank-certificate',
             'Wrong repository or finite publisher route')
        need(re.fullmatch(r'[0-9a-f]{40}', result['workflow_commit'] or ''),
             'Invalid source commit')
        need(re.fullmatch(r'[0-9a-f]{64}', args.expected_inputs_sha),
             'Invalid input manifest SHA')
        packet = Path(args.packet)
        need(packet == workspace / PACKET_REL, 'Wrong diagnostic packet path')
        input_file = packet / 'inputs.json'
        need(input_file.is_file() and not input_file.is_symlink() and
             input_file.stat().st_size <= (1 << 20), 'Invalid input manifest')
        input_raw = input_file.read_bytes()
        need(sha(input_raw) == args.expected_inputs_sha, 'Input manifest changed')
        plan = json.loads(input_raw)
        need(plan['schema'] == 'p196-fixed-ten-pair-diagnostic-inputs-v1',
             'Wrong diagnostic schema')
        need(plan['module_order'] == list(MODULES) and
             plan['expected_module_count'] == 10 and
             plan['expected_pair_file_count'] == 20, 'Changed ten-pair scope')
        need(plan['cache_key'] == CACHE_KEY and plan['cache_path'] == 'lean/.lake'
             and plan['ledger_path'] == LEDGER_REL and
             plan['toolchain'] == TOOLCHAIN and plan['limits'] == LIMITS,
             'Changed exact cache, toolchain, or bounds')
        need(plan['acceptance_contract'] == NO_ACCEPTANCE,
             'Diagnostic acceptance boundary changed')
        need(plan['old_packet']['repository_path'] == OLD_PACKET_REL and
             plan['old_packet']['inputs_sha256'] == OLD_INPUTS_SHA and
             plan['old_packet']['exporter_sha256'] == OLD_EXPORTER_SHA,
             'Original pure-loader identity changed')
        need(set(plan['control_files']) == {'observe_pairs.py', 'output_schema.json'},
             'Unexpected diagnostic controls')
        for name, pin in plan['control_files'].items():
            need(pin['path'] == name, 'Control filename differs')
            raw = frozen_bytes(packet, pin)
            if name == 'observe_pairs.py':
                need(Path(__file__).resolve() == (packet / name).resolve(),
                     'Wrong diagnostic producer')
            writer.put('diagnostic_packet/' + name, raw)
        writer.put('diagnostic_packet/inputs.json', input_raw)

        old_root = workspace / OLD_PACKET_REL
        loader, old, report, report_raw, old_raw = load_original_packet(old_root)
        need([m for m in old['import_order'] if m != FOUNDATION] == list(MODULES),
             'Historical import order differs from ten-pair scope')
        need(plan['foundation_context'] == old['foundation_context'],
             'Supplied Foundation context changed')
        need(plan['proof_acceptance_origin'] == old['proof_acceptance_origin'],
             'Historical report identity changed')
        expected_rows = []
        for module in MODULES:
            pin = old['modules'][module]
            stem = 'lean/.lake/build/lib/lean/' + module.replace('.', '/')
            expected_rows.append({
                'module': module, 'source_sha256': pin['source_sha256'],
                'source_bytes': pin['source_bytes'], 'imports': pin['imports'],
                'expected_original_accepted_key': pin['accepted_key'],
                'object_path': stem + '.olean', 'trace_path': stem + '.trace'})
        need(plan['modules'] == expected_rows, 'Diagnostic rows changed')
        result['original_packet_files'] = preserve_original_inputs(
            writer, old_root, loader, old, report_raw, old_raw)
        result['original_source_commit'] = old['source_commit']
        result['proof_acceptance_origin'] = old['proof_acceptance_origin']
        result['transport_cache_origin'] = old['transport_cache_origin']
        result['foundation_context'] = old['foundation_context']
        result['foundation_cache_pair_visited'] = False

        references = plan['historical_failure']
        raw_failure = frozen_bytes(workspace, references['result'])
        raw_scope = frozen_bytes(workspace, references['restoration_estimate'])
        raw_old_ledger = frozen_bytes(workspace, references['observed_ledger'])
        failed, scope = json.loads(raw_failure), json.loads(raw_scope)
        need(failed['workflow_run'] == '51685936996' and
             failed['workflow_attempt'] == '1' and
             failed['workflow_commit'] == '8fdc41f40e75a6599d6ca00a8b7689701599cf74'
             and failed['status'] == 'COPY_NOT_ACCEPTED' and
             failed['accepted_transport'] is False and failed['accepted_modules'] == {},
             'Historical failed-copy status changed')
        need(scope['remaining_import_order'] == list(MODULES) and
             scope['missing_transport_count'] == 10, 'Historical scope differs')
        need(len(scope['missing_transports']) == 10, 'Historical row count differs')
        for module, row in zip(MODULES, scope['missing_transports']):
            pin = old['modules'][module]
            need(row['module'] == module and
                 row['expected_original_accepted_key'] == pin['accepted_key'] and
                 row['source']['sha256'] == pin['source_sha256'] and
                 row['direct_imports'] == pin['imports'],
                 'Historical source/key/import row differs')
        result['historical_failure'] = {
            'result': writer.put('prior_failure/result.json', raw_failure),
            'restoration_estimate': writer.put(
                'prior_failure/restoration_estimate.json', raw_scope),
            'observed_ledger': writer.put('prior_failure/observed-ledger.json',
                                         raw_old_ledger),
            'status_preserved': 'COPY_NOT_ACCEPTED',
            'accepted_transport_preserved': False}
        result['source_provenance_status'] = 'EXACT_ORIGINAL_PURE_CHECK_PACKET_PASSED'
        restore = result['cache_restore']
        if not (restore['restore_outcome'] == 'success' and
                restore['cache_hit'] == 'true' and
                restore['primary_key'] == CACHE_KEY and
                restore['matched_key'] == CACHE_KEY):
            result['status'] = 'EXACT_CACHE_UNAVAILABLE_NO_OBSERVATIONS'
            raise RuntimeError('The single exact retained cache was not restored')

        reader = FixedReader(workspace)
        before, before_raw = reader.read(LEDGER_REL, LIMITS['max_ledger_bytes'])
        result['ledger_before'] = before
        ledger = None
        if before_raw is not None:
            result['ledger_before_evidence'] = writer.put(
                'evidence/observed-ledger.before.json', before_raw)
            result['same_ledger_bytes_as_prior_failed_copy'] = (
                sha(before_raw) == sha(raw_old_ledger))
            if before['status'] == 'PRESENT_STABLE':
                try:
                    parsed = json.loads(before_raw)
                    if isinstance(parsed, dict):
                        ledger = parsed
                        result['ledger_parse_status'] = 'JSON_OBJECT'
                    else:
                        result['ledger_parse_status'] = 'NOT_A_JSON_OBJECT'
                except (ValueError, UnicodeDecodeError):
                    result['ledger_parse_status'] = 'INVALID_JSON'
        result.setdefault('ledger_parse_status', 'LEDGER_UNAVAILABLE')

        for expected in expected_rows:
            module = expected['module']
            object_record, object_raw = reader.read(
                expected['object_path'], LIMITS['max_cache_file_bytes'])
            trace_record, trace_raw = reader.read(
                expected['trace_path'], LIMITS['max_cache_file_bytes'])
            entry = ledger_lookup(ledger, module,
                                  expected['expected_original_accepted_key'])
            row = {
                **expected, 'object': object_record, 'trace': trace_record,
                'ledger_entry': entry, 'observed_replay_key': None,
                'pair_status': pair_status(object_record, trace_record),
                'copied_matching_pair': None,
                'evidence_semantics': 'ORIGINAL_REPORTED_OBSERVATION_ONLY',
                'new_proof_acceptance': False}
            if row['pair_status'] is None:
                # Both genuine stable files are required. No empty substitute.
                key = hashlib.sha256(TOOLCHAIN.encode())
                key.update(object_raw)
                key.update(trace_raw)
                row['observed_replay_key'] = key.hexdigest()
                if key.hexdigest() == expected['expected_original_accepted_key']:
                    row['pair_status'] = 'MATCH_WITH_PRESENT_TRACE_' + entry['status']
                    stem = 'matching_pairs/' + module.replace('.', '/')
                    row['copied_matching_pair'] = {
                        'object': writer.put(stem + '.olean', object_raw),
                        'trace': writer.put(stem + '.trace', trace_raw)}
                    row['evidence_semantics'] = (
                        'COPIED_RAW_PAIR_CAN_BE_INDEPENDENTLY_REHASHED_NO_NEW_ACCEPTANCE')
                    result['matching_pair_count'] += 1
                else:
                    row['pair_status'] = 'KEY_MISMATCH_WITH_PRESENT_TRACE'
            result['observations'][module] = row
            del object_raw, trace_raw

        after, after_raw = reader.read(LEDGER_REL, LIMITS['max_ledger_bytes'])
        result['ledger_after'] = after
        if after_raw is not None:
            if before_raw is not None and after_raw == before_raw:
                result['ledger_after_evidence'] = result['ledger_before_evidence']
            else:
                result['ledger_after_evidence'] = writer.put(
                    'evidence/observed-ledger.after.json', after_raw)
        stable_ledger = (
            before['status'] == after['status'] == 'PRESENT_STABLE' and
            before_raw == after_raw and before['before'] == after['after'])
        missing_ledger = before['status'] == after['status'] == 'MISSING'
        result['ledger_unchanged'] = stable_ledger
        result['ledger_consistently_missing'] = missing_ledger
        pair_observations_complete = all(
            row[k]['status'] in OBSERVATION_COMPLETE
            for row in result['observations'].values() for k in ('object', 'trace'))
        result['pair_observations_complete'] = pair_observations_complete
        counts = {}
        for row in result['observations'].values():
            counts[row['pair_status']] = counts.get(row['pair_status'], 0) + 1
        result['pair_status_counts'] = counts
        if (len(result['observations']) == 10 and pair_observations_complete and
                (stable_ledger or missing_ledger)):
            result['status'] = 'DIAGNOSTIC_COMPLETE_OBSERVATIONS_ONLY'
        else:
            result['status'] = 'DIAGNOSTIC_INCOMPLETE_OBSERVATIONS_ONLY'
    except Exception as exc:
        result['errors'].append({'type': type(exc).__name__, 'message': str(exc)})
    finally:
        if reader is not None:
            result['cache_read_attempts'] = reader.attempts
            result['cache_bytes_read'] = reader.total_bytes
            result['cache_read_elapsed_seconds'] = time.monotonic() - reader.started
            permitted = {LEDGER_REL}
            for module in MODULES:
                stem = 'lean/.lake/build/lib/lean/' + module.replace('.', '/')
                permitted.update((stem + '.olean', stem + '.trace'))
            need(set(reader.attempts) <= permitted, 'Unexpected observed cache path')
            need(reader.attempts.count(LEDGER_REL) <= 2,
                 'Ledger was observed more than twice')
        result.update(NO_ACCEPTANCE)
        writer.put('result.json', json_bytes(result))
    print(json.dumps({
        'status': result['status'], 'observed_modules': len(result['observations']),
        'matching_pair_count': result['matching_pair_count'],
        'new_proof_acceptance': False, 'accepted_transport': False,
        'proof_invocations': 0}))
    return 0 if result['status'] == 'DIAGNOSTIC_COMPLETE_OBSERVATIONS_ONLY' else 2

if __name__ == '__main__':
    sys.exit(main())
