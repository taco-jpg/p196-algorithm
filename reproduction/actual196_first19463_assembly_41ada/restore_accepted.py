#!/usr/bin/env python3
"""Restore exact completed FirstPattern19463 increments; never invoke a proof tool."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import zipfile

ROOT = Path('/workspace/scratch/41adaf5a294f')
DELTA = ROOT / 'post_v13_defect_delta'
OUT = ROOT / 'post_v13_defect_delta/first_pattern19463_instances'
BASE = DELTA / 'local_lean'
SOURCE_MANIFEST = '35bf4a313ad52427ee4a09802d76317912404fde5620416353c1ba7940a89808'
PILOT_RECEIPT = 'af6c9179202c6b6cdbdf9ae8eae599ee03b9ba1cb96117d97f24adfd2d455b81'
COMPILE = '6ee27e9c234503df175b952861ae528f1b2b3b89b6dadf0afe4766c3976a045d'
REPLAY = '623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359'
INTERVALS = [(1 + 16*i, min(16 + 16*i, 210)) for i in range(14)]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def safe_relative(name):
    path = PurePosixPath(name)
    need(not path.is_absolute() and '..' not in path.parts and
         str(path) == name and name != '.', 'Noncanonical payload path')
    need(name.startswith('post_v13_defect_delta/') or
         name.startswith('post_v13_defect_delta/first_pattern19463_instances/'),
         'Payload is outside the original evidence roots')
    return Path(name)


def source_member(name):
    path = Path(name)
    need(path.is_absolute() and path.is_relative_to(ROOT), 'Original absolute source path required')
    return safe_relative(path.relative_to(ROOT).as_posix()).as_posix()


def main():
    need(__debug__, 'Python optimization is forbidden')
    parser = argparse.ArgumentParser()
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--plan-sha256', required=True)
    parser.add_argument('--archive-directory', type=Path, required=True)
    args = parser.parse_args()
    plan_raw = args.plan.read_bytes()
    need(sha(plan_raw) == args.plan_sha256, 'Assembly plan pin differs')
    plan = json.loads(plan_raw)
    need(plan['status'] == 'FROZEN_READY_ALL211_ACCEPTED' and
         [(a['first'], a['last']) for a in plan['increment_inputs']] == INTERVALS,
         'Complete accepted increment scope is required')
    need(file_sha(OUT / 'manifest.json') == SOURCE_MANIFEST and
         file_sha(DELTA / 'run_local_new_module.py') == COMPILE and
         file_sha(DELTA / 'run_first_transport_replay.py') == REPLAY,
         'Original source manifest or proof helper differs')
    source_rows = json.loads((OUT / 'manifest.json').read_text())['modules'][1:]
    bootstrap_path = DELTA / 'transport_kernel_verification/FirstPattern19463Instances.Part000/attempt_0001/receipt.json'
    need(file_sha(bootstrap_path) == PILOT_RECEIPT, 'Accepted pilot receipt differs')
    bootstrap = json.loads(bootstrap_path.read_text())
    need(bootstrap['status'] == 'PASS' and bootstrap['before'] == bootstrap['after'] and
         bootstrap['module'] == 'P196.FoldedDFAMonitor.Native22Refutation.FirstPattern19463Instances.Part000',
         'Original accepted pilot identity differs')
    old = dict(bootstrap['before'])
    del old[bootstrap['module']]
    need(len(old) == 41 and old == plan['base_imports'], 'Original import boundary differs')
    names = {a['inner_name'] for a in plan['increment_inputs']}
    need({p.name for p in args.archive_directory.iterdir()} == names,
         'The exact fourteen completed increment archives are required')
    receipt_path = OUT / 'hosted_assembly_result/import_restoration.json'
    need(not receipt_path.exists(), 'Preserve the prior restoration receipt')
    payload, accepted_rows, archive_rows = {}, [], []
    for entry in plan['increment_inputs']:
        archive = args.archive_directory / entry['inner_name']
        need(archive.is_file() and not archive.is_symlink() and
             archive.stat().st_size == entry['inner_bytes'] and
             file_sha(archive) == entry['inner_sha256'], 'Exact inner archive differs')
        first, last = entry['first'], entry['last']
        manifest_name = ('post_v13_defect_delta/first_pattern19463_instances/'
                         f'accepted_increment_{first:03d}_{last:03d}.json')
        with zipfile.ZipFile(archive) as z:
            names_here = z.namelist()
            need(len(names_here) == len(set(names_here)) and z.testzip() is None,
                 'Duplicate or corrupt ZIP payload')
            for name in names_here:
                safe_relative(name)
            raw = z.read(manifest_name)
            need(sha(raw) == entry['increment_manifest_sha256'], 'Increment manifest differs')
            manifest = json.loads(raw)
            need(manifest['status'] == 'COMPILE_OFFICIAL_REPLAY_AXIOM_PASS' and
                 (manifest['first_part'], manifest['last_part']) == (first, last) and
                 manifest['old_dependency_proof_executions'] == 0 and
                 [row['index'] for row in manifest['modules']] == list(range(first, last + 1)),
                 'Completed interval or original gate status differs')
            need(set(names_here) == set(manifest['files']) | {manifest_name},
                 'Complete original payload inventory is required')
            for name in names_here:
                data = z.read(name)
                if name != manifest_name:
                    pin = manifest['files'][name]
                    need(len(data) == pin['bytes'] and sha(data) == pin['sha256'],
                         'Original payload bytes differ')
                need(name not in payload or payload[name] == data,
                     'Different bytes at a shared historical path')
                payload[name] = data
            union = dict(old)
            for row in manifest['modules']:
                source = source_rows[row['index']]
                need(all(row[k] == source[k] for k in
                         ['module', 'saved_ids', 'learned_indices', 'endpoints']) and
                     row['source_sha256'] == source['sha256'], 'Original source row differs')
                current = {'source': row['source_sha256'], 'object': row['object_sha256']}
                union[row['module']] = current
                need(sha(z.read(source_member(source['path']))) == current['source'] and
                     sha(z.read(str(PurePosixPath(source_member(source['path'])).with_suffix('.olean')))) ==
                     current['object'], 'Source or accepted object differs')
                official_raw = z.read(row['official_receipt'])
                official = json.loads(official_raw)
                need(sha(official_raw) == row['official_receipt_sha256'] and
                     official['status'] == 'PASS' and official['module'] == row['module'] and
                     official['before'] == official['after'] == dict(old, **{row['module']: current}) and
                     official['endpoints'] == row['endpoints'] and
                     official['source_recompile'] is False and
                     official['checker_sha256'] == bootstrap['checker_sha256'] and
                     official['compiler_sha256'] == bootstrap['compiler_sha256'] and
                     official['address_space_limit_bytes'] == 8 * 1024**3 and
                     official['timeout_per_step'] == 1200, 'Original official acceptance differs')
                need([s['stage'] for s in official['steps']] ==
                     ['official_kernel_replay', 'imported_axiom_audit'], 'Original gate order differs')
                parent = PurePosixPath(row['official_receipt']).parent
                for stage in official['steps']:
                    log = z.read(str(parent / (stage['stage'] + '.log')))
                    need(stage['returncode'] == 0 and sha(log) == stage['log_sha256'],
                         'Original official log differs')
                audit = log.decode()
                need(all("'" + e + "'" in audit for e in row['endpoints']) and
                     'sorryAx' not in audit and 'Lean.ofReduceBool' not in audit,
                     'Original endpoint audit differs')
                for match in re.findall(r'depends on axioms:\s*\[([^]]*)\]', audit, re.S):
                    need({v.strip() for v in match.split(',') if v.strip()} <=
                         {'propext', 'Quot.sound', 'Classical.choice'}, 'Unexpected retained axiom')
                compiled_raw = z.read(row['compile_receipt'])
                compiled = json.loads(compiled_raw)
                parent = PurePosixPath(row['compile_receipt']).parent
                need(sha(compiled_raw) == row['compile_receipt_sha256'] and
                     compiled['status'] == 'COMPILER_SUCCESS' and compiled['returncode'] == 0 and
                     compiled['module'] == row['module'] and compiled['harness_sha256'] == COMPILE and
                     compiled['source_sha256'] == current['source'] and
                     compiled['object_sha256'] == current['object'] and
                     compiled['virtual_memory_limit_bytes'] == 8 * 1024**3 and
                     compiled['timeout_seconds'] == 1200 and
                     sha(z.read(str(parent / 'source.lean.snapshot'))) == current['source'] and
                     sha(z.read(str(parent / 'module.olean'))) == current['object'] and
                     sha(z.read(str(parent / 'compiler.log'))) == compiled['compiler_log_sha256'],
                     'Original compiler receipt, snapshot or log differs')
                accepted_rows.append(row)
            need(manifest['snapshot_closure'] == union, 'Original complete input closure differs')
        archive_rows.append({**entry, 'inner_verified_here': True,
                             'outer_digest_checked_here': False,
                             'outer_digest_provenance': 'Previously retained owner readback'})
    need([r['index'] for r in accepted_rows] == list(range(1, 211)),
         'Accepted increment coverage differs')
    for name, data in payload.items():
        target = ROOT / safe_relative(name)
        need(not target.is_symlink(), 'Refuse a symlink destination')
        for ancestor in target.parents:
            if ancestor == ROOT:
                break
            need(not ancestor.is_symlink(), 'Refuse a symlink destination ancestor')
        if target.exists():
            need(target.is_file() and target.read_bytes() == data,
                 'Preserve differing existing evidence: ' + name)
    for name, data in payload.items():
        target = ROOT / safe_relative(name)
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open('xb') as handle:
                handle.write(data)
                handle.flush()
                os.fsync(handle.fileno())
    need(len(plan['accepted_imports']) == 253, 'Complete original import scope differs')
    for module, pins in plan['accepted_imports'].items():
        stem = BASE.joinpath(*module.split('.'))
        need(file_sha(stem.with_suffix('.lean')) == pins['source'] and
             file_sha(stem.with_suffix('.olean')) == pins['object'],
             'Restored accepted source or object differs: ' + module)
    result = {'schema': 'p196-first19463-completed-increment-restoration-v1',
              'status': 'READY_ALL211_ACCEPTED_PARTS_NOT_A_NEW_PROOF',
              'plan_sha256': args.plan_sha256, 'helper_sha256': file_sha(Path(__file__)),
              'archives': archive_rows, 'accepted_rows': accepted_rows,
              'accepted_imports': plan['accepted_imports'], 'restored_payload_files': len(payload),
              'project_compilations': 0, 'official_replays': 0, 'axiom_audits': 0}
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    with receipt_path.open('x') as handle:
        json.dump(result, handle, indent=2, sort_keys=True)
        handle.write('\n')
    print(json.dumps({'receipt': str(receipt_path), 'sha256': file_sha(receipt_path),
                      'status': result['status'], 'restored_payload_files': len(payload)}))


if __name__ == '__main__':
    main()
