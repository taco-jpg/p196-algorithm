#!/usr/bin/env python3
"""Restore completed leaf bookkeeping so the unchanged queue skips accepted work."""
import argparse
import importlib.util
import json
from pathlib import Path
import zipfile

import restore_bootstrap as B

PLAN_SHA = '5f6530be25c642490c1b3330b9f87ffb0b4d1b657e8082da09b289adc1cc8578'


def main():
    B.need(__debug__, 'Python optimization is forbidden')
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive-directory', type=Path, required=True)
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    plan_file = package / 'completed_increments.json'
    B.need(B.digest(plan_file) == PLAN_SHA, 'Frozen completed-increment plan differs')
    plan = json.loads(plan_file.read_text())
    root = B.ROOT
    evidence = root / 'post_v13_defect_delta/pattern24507_hosted_bootstrap'
    base = json.loads((evidence / 'bootstrap_receipt.json').read_text())
    B.need(base['status'] == 'READY_EXACT_TOOLS_AND_40_IMPORTS_NOT_A_PROOF' and
           base['plan_sha256'] == B.PLAN_SHA and base['target_acceptance'] == 'PENDING',
           'Exact restoration-only bootstrap must precede increment recovery')
    receipt_path = evidence / 'completed_increment_restoration.json'
    B.need(not receipt_path.exists(), 'Use the original completed-increment restoration once')
    for item in plan['archives']:
        B.bound(args.archive_directory / item['file_name'], item)
    record = {'status': 'RESTORING_COMPLETED_INCREMENT_BYTES', 'Lean_invocations': 0,
              'official_replays_repeated': 0, 'new_acceptance': False,
              'plan_sha256': PLAN_SHA, 'target_part022_acceptance': 'PENDING'}
    B.write_json(receipt_path, record)
    try:
        B.copy_exact(plan_file, evidence / 'completed_increments.json')
        B.copy_exact(Path(__file__), evidence / 'restore_completed_increments.py')
        accepted = []
        for item in plan['archives']:
            folder = evidence / 'completed_increment_archives' / item['library_file_id']
            B.unpack_zip(args.archive_directory / item['file_name'], folder)
            manifest_path = folder / B.relative(item['manifest_path'])
            B.need(B.digest(manifest_path) == item['manifest_sha256'], 'Increment manifest differs')
            manifest = json.loads(manifest_path.read_text())
            B.need(manifest['status'] == 'COMPILE_OFFICIAL_REPLAY_AXIOM_PASS' and
                   manifest['modules'] == item['modules'], 'Accepted module map differs')
            files = manifest['files']
            actual = {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}
            B.need(actual == set(files) | {item['manifest_path']}, 'Unexpected increment payload')
            for name, identity in files.items():
                path = folder / B.relative(name)
                B.bound(path, identity)
                B.copy_exact(path, root / B.relative(name))
            B.copy_exact(manifest_path, root / B.relative(item['manifest_path']))
            accepted.extend(item['modules'])
        B.need(len(accepted) == 24 and
               sorted(row['module'] for row in accepted) == plan['accepted_modules'],
               'Completed module coverage differs')
        helper = root / 'post_v13_defect_delta/run_first_transport_replay.py'
        B.need(B.digest(helper) == B.REPLAY_HELPER_SHA, 'Official replay helper changed')
        spec = importlib.util.spec_from_file_location('accepted_increment_closure_read_only', helper)
        harness = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(harness)
        checked = []
        for row in accepted:
            receipt_file = root / B.relative(row['official_receipt'])
            B.need(B.digest(receipt_file) == row['official_receipt_sha256'], 'Accepted receipt differs')
            receipt = json.loads(receipt_file.read_text())
            actual = harness.closure(row['module'])
            B.need(receipt['status'] == 'PASS' and receipt['before'] == receipt['after'] == actual and
                   actual[row['module']] == {'source': row['source_sha256'], 'object': row['object_sha256']},
                   'Accepted full closure differs')
            B.need([x['stage'] for x in receipt['steps']] ==
                   ['official_kernel_replay', 'imported_axiom_audit'], 'Accepted stages differ')
            for step in receipt['steps']:
                log = receipt_file.parent / (step['stage'] + '.log')
                B.need(step['returncode'] == 0 and B.digest(log) == step['log_sha256'],
                       'Accepted stage log differs')
            compile_file = root / B.relative(row['compile_receipt'])
            B.need(B.digest(compile_file) == row['compile_receipt_sha256'], 'Compile receipt differs')
            compiled = json.loads(compile_file.read_text())
            B.need(compiled['status'] == 'COMPILER_SUCCESS' and compiled['returncode'] == 0 and
                   compiled['source_sha256'] == row['source_sha256'] and
                   compiled['object_sha256'] == row['object_sha256'], 'Compile identity differs')
            B.need(B.digest(compile_file.parent / 'compiler.log') == compiled['compiler_log_sha256'],
                   'Compile log differs')
            checked.append({'module': row['module'], 'source_sha256': row['source_sha256'],
                            'object_sha256': row['object_sha256'],
                            'official_receipt_sha256': row['official_receipt_sha256'],
                            'full_current_closure_matches': True})
        record.update(status='READY_ACCEPTED_CORE_ASSEMBLYCORE_PARTS000_021_NOT_A_NEW_PROOF',
                      accepted_modules=checked, accepted_parts=plan['accepted_parts'],
                      unchanged_queue_sha256=B.digest(root /
                          'post_v13_environment_delta/pattern24507_instances/run_queue.py'))
        B.need(record['unchanged_queue_sha256'] ==
               'fcea056157b5b977bb14ed2da3b346e78c5c85068f662d4d0388c19b05699272',
               'Original queue source differs')
        B.write_json(receipt_path, record)
        print(json.dumps({'status': record['status'], 'accepted_modules': len(checked),
                          'official_replays_repeated': 0, 'part022': 'PENDING'}))
    except BaseException as error:
        record.update(status='FAILED_OR_INCOMPLETE_NO_PROOF_EXECUTION', error=repr(error))
        B.write_json(receipt_path, record)
        raise


if __name__ == '__main__':
    main()
