#!/usr/bin/env python3
"""Bind the independently accepted seven actual outputs; never invoke Lean."""
import argparse
import copy
import json
import os
from pathlib import Path
import zipfile
from portable_common import digest, pin, require, save_json, verify

OUT = Path(__file__).resolve().parent
ROOT = OUT.parent
RUN_ID = 51659643138
ARTIFACT_ID = 17798116988
SOURCE_COMMIT = 'a63d625ed9b278de483aa4ef7e7fb5bf0e0b5c9a'
ARCHIVE = {'bytes': 7307568,
    'sha256': '356a13d0327bda4151a6e84e82e3f4e8eecba4ae265c2d02d3f9083a088fb2ec'}
EXECUTED_PINS = '8496ad5d128f53ed8b845aec7ed4cc4fdb8204cb0d1b91983a68b11674153a37'


def pair(record):
    return {key: record[key] for key in ['bytes', 'sha256']}


def link_exact(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists():
        require(pin(destination) == pin(source), 'existing retained bytes changed')
    else:
        os.link(source, destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--acceptance-sha256', required=True)
    args = parser.parse_args()
    accepted_path = ROOT / 'first10_continuation_acceptance/acceptance.json'
    verify(accepted_path, {'sha256': args.acceptance_sha256})
    accepted = json.loads(accepted_path.read_text())
    require(accepted['status'] == 'SEVEN_NEW_NATIVE_MODULES_ACCEPTED_THREE_PRIOR_OBJECTS_REUSED' and
            accepted['run_id'] == RUN_ID and accepted['artifact_id'] == ARTIFACT_ID and
            accepted['source_commit'] == SOURCE_COMMIT and accepted['run_attempt'] == 1 and
            accepted['whole_workflow_status'] == 'completed' and
            accepted['whole_workflow_conclusion'] == 'success' and
            accepted['released_profile']['sha256'] == EXECUTED_PINS and
            accepted['native_processes_in_this_validation'] == accepted['network_requests'] == 0,
            'exact independent actual-results acceptance')
    require(pair(accepted['actual_archive']) == ARCHIVE, 'independently reviewed actual archive')
    accepted_rows = {row['module']: row for row in accepted['modules']}
    require(len(accepted_rows) == len(accepted['modules']) == 7, 'exact seven newly accepted modules')

    old_raw = (OUT / 'pins.json').read_bytes()
    p = json.loads(old_raw)
    require(p['preparation_hold'] and p['result_artifacts']['remaining7'] is None,
            'only unresolved held slot may be bound')
    rows = [row for row in p['prerequisites'] if row['artifact'] == 'remaining7']
    require({row['module'] for row in rows} == set(accepted_rows), 'unchanged seven-module scope')
    actual = ROOT / 'first10_continuation_actual'
    source_archive = actual / 'artifact.zip'
    verify(source_archive, ARCHIVE)
    run = json.loads((actual / 'run.json').read_text())
    artifacts = json.loads((actual / 'artifacts.json').read_text())['artifacts']
    metadata = next(row for row in artifacts if row['id'] == ARTIFACT_ID)
    require(run['id'] == RUN_ID and run['run_attempt'] == 1 and run['head_sha'] == SOURCE_COMMIT and
            run['status'] == 'completed' and run['conclusion'] == 'success', 'actual completed workflow facts')
    require(metadata['workflow_run']['id'] == RUN_ID and
            metadata['workflow_run']['head_sha'] == SOURCE_COMMIT and
            metadata['size_in_bytes'] == ARCHIVE['bytes'] and
            metadata['digest'] == 'sha256:' + ARCHIVE['sha256'], 'actual artifact metadata')

    with zipfile.ZipFile(source_archive) as archive:
        raw_profile = archive.read('pins.json')
        require(digest(raw_profile) == EXECUTED_PINS, 'exact actual executed profile')
        executed = json.loads(raw_profile)
        actual_targets = {row['module']: row for row in executed['targets']}
        require(executed['runtime'] == p['runtime'], 'same retained compiler/checker runtime')
        for row in rows:
            item = accepted_rows[row['module']]
            require(all(item[field] == row[field] == actual_targets[row['module']][field]
                        for field in ['source', 'audit', 'endpoints']), 'unchanged source/audit/endpoint scope')
            require(actual_targets[row['module']]['imports'] == row['imports'], 'unchanged import declarations')
            require([stage['stage'] for stage in item['stages']] == ['compile', 'replay', 'audit'],
                    'three ordered actual stage receipts')
            for stage in item['stages']:
                receipt_raw = archive.read(stage['receipt']['member'])
                require({'bytes': len(receipt_raw), 'sha256': digest(receipt_raw)} == pair(stage['receipt']),
                        'exact original receipt bytes')
                receipt = json.loads(receipt_raw)
                require(receipt['status'] == 'PASSED' and receipt['returncode'] == 0 and
                        receipt['module'] == row['module'] and receipt['stage'] == stage['stage'] and
                        receipt['origin_pins_sha256'] == EXECUTED_PINS and
                        receipt['input_pins'] == receipt['after_pins'] and
                        'after_state_capture_error' not in receipt, 'unchanged successful original native stage')
            source_raw = archive.read(item['source_member'])
            require({'bytes': len(source_raw), 'sha256': digest(source_raw)} == row['source'],
                    'exact original source snapshot')
            object_raw = archive.read(item['object']['member'])
            require({'bytes': len(object_raw), 'sha256': digest(object_raw)} == pair(item['object']),
                    'exact retained accepted object')
            row.update(status='ACCEPTED_ACTUAL_THREE_STAGES', source_member=item['source_member'],
                object=pair(item['object']), object_member=item['object']['member'],
                stages=[{'stage': stage['stage'], 'receipt': stage['receipt']} for stage in item['stages']])

    folder = OUT / 'prerequisites/remaining7'
    link_exact(source_archive, folder / 'artifact.zip')
    link_exact(accepted_path, folder / 'acceptance.json')
    p['result_artifacts']['remaining7'] = {'kind': 'three_passed_stages',
        'file': 'prerequisites/remaining7/artifact.zip', **ARCHIVE, 'zip_sha256': ARCHIVE['sha256'],
        'artifact_id': ARTIFACT_ID, 'artifact_name': metadata['name'], 'run_id': RUN_ID,
        'run_attempt': 1, 'source_commit': SOURCE_COMMIT, 'expected_conclusion': 'success',
        'pins_sha256': EXECUTED_PINS,
        'acceptance_receipt': {'file': 'prerequisites/remaining7/acceptance.json', **pin(folder / 'acceptance.json')}}
    catalog_path = OUT / 'import_catalog.json'
    catalog_raw = catalog_path.read_bytes()
    catalog = json.loads(catalog_raw)
    catalog['pending_or_recent_prerequisites'] = copy.deepcopy(p['prerequisites'])
    history = OUT / 'history'
    history.mkdir(exist_ok=True)
    (history / ('pins_' + digest(old_raw) + '.json')).write_bytes(old_raw)
    (history / ('catalog_' + digest(catalog_raw) + '.json')).write_bytes(catalog_raw)
    save_json(catalog_path, catalog)
    p['import_catalog'].update(pin(catalog_path))
    p['prepared_files']['import_catalog.json'] = pin(catalog_path)
    p['prepared_files']['prerequisites/remaining7/acceptance.json'] = pin(folder / 'acceptance.json')
    p['pending_result_modules'] = [item['module'] for item in p['prerequisites'] if item['object'] is None]
    require(not p['pending_result_modules'], 'all eleven actual prerequisite objects are now resolved')
    save_json(OUT / 'pins.json', p)
    (OUT / 'pins.json.sha256').write_text(pin(OUT / 'pins.json')['sha256'] + '\n')
    receipt = {'status': 'ALL_ELEVEN_ACTUAL_PREREQUISITES_BOUND_PROFILE_HELD',
        'previous_pins_sha256': digest(old_raw), 'pins': pin(OUT / 'pins.json'),
        'remaining7_acceptance': pin(accepted_path), 'actual_archive': ARCHIVE,
        'accepted_prerequisite_modules': 11, 'pending_prerequisites': 0,
        'source_changes': 0, 'native_processes': 0, 'network_requests': 0, 'reference_mutations': 0}
    save_json(OUT / 'remaining7_binding_receipt.json', receipt)
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
