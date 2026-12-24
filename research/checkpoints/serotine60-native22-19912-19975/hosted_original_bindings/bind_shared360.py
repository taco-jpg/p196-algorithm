#!/usr/bin/env python3
"""Bind the already accepted actual shared360 output; keep the profile held."""
import copy
import json
from pathlib import Path
import zipfile
from portable_common import digest, pin, require, save_json, verify

OUT = Path(__file__).resolve().parent
ROOT = OUT.parent

def main():
    accepted_path = ROOT / 'shared360_acceptance/acceptance.json'
    verify(accepted_path, {'sha256': 'b71ea512aafafdbe4fe0ba6bacc7f3141cd07f69488829b24ceeaf525083d636'})
    accepted = json.loads(accepted_path.read_text())
    require(accepted['status'] == 'ALL_THREE_ACTUAL_NATIVE_STAGES_ACCEPTED' and
            accepted['run_id'] == 51659157094 and accepted['artifact_id'] == 17797054621 and
            accepted['native_processes_in_this_validation'] == accepted['network_requests'] == 0,
            'actual established shared360 acceptance')
    old_raw = (OUT / 'pins.json').read_bytes()
    p = json.loads(old_raw)
    require(p['preparation_hold'] and p['result_artifacts']['shared360'] is None, 'only unresolved held slot may be bound')
    rows = [row for row in p['prerequisites'] if row['artifact'] == 'shared360']
    require(len(rows) == 1, 'one shared360 module')
    row = rows[0]
    require(accepted['module'] == row['module'] and all(accepted[field] == row[field]
            for field in ['source', 'audit', 'endpoints']), 'unchanged prepared source/type scope')
    source_archive = ROOT / 'shared360_actual/artifact.zip'
    verify(source_archive, accepted['actual_archive'])
    folder = OUT / 'prerequisites/shared360'
    folder.mkdir(parents=True, exist_ok=True)
    (folder / 'artifact.zip').write_bytes(source_archive.read_bytes())
    (folder / 'acceptance.json').write_bytes(accepted_path.read_bytes())
    with zipfile.ZipFile(source_archive) as archive:
        require(digest(archive.read('pins.json')) == accepted['released_profile']['sha256'], 'actual executed shared360 profile')
        source_member = accepted['stages'][0]['receipt']['member'].rsplit('/', 1)[0] + '/source.lean.snapshot'
        raw = archive.read(source_member)
        require({'bytes': len(raw), 'sha256': digest(raw)} == row['source'], 'actual source snapshot')
        raw = archive.read(accepted['object']['member'])
        require({'bytes': len(raw), 'sha256': digest(raw)} == {k: accepted['object'][k] for k in ['bytes', 'sha256']}, 'actual retained object')
    metadata = json.loads((ROOT / 'shared360_actual/artifacts.json').read_text())['artifacts'][0]
    row.update(status='ACCEPTED_ACTUAL_THREE_STAGES', source_member=source_member,
        object={k: accepted['object'][k] for k in ['bytes', 'sha256']}, object_member=accepted['object']['member'],
        stages=[{'stage': stage['stage'], 'receipt': stage['receipt']} for stage in accepted['stages']])
    p['result_artifacts']['shared360'] = {'kind': 'three_passed_stages',
        'file': 'prerequisites/shared360/artifact.zip', **pin(folder / 'artifact.zip'),
        'zip_sha256': accepted['actual_archive']['sha256'], 'artifact_id': accepted['artifact_id'],
        'artifact_name': metadata['name'], 'run_id': accepted['run_id'], 'run_attempt': accepted['run_attempt'],
        'source_commit': accepted['source_commit'], 'expected_conclusion': accepted['whole_workflow_conclusion'],
        'pins_sha256': accepted['released_profile']['sha256'],
        'acceptance_receipt': {'file': 'prerequisites/shared360/acceptance.json', **pin(folder / 'acceptance.json')}}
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
    p['prepared_files']['prerequisites/shared360/acceptance.json'] = pin(folder / 'acceptance.json')
    p['pending_result_modules'] = [item['module'] for item in p['prerequisites'] if item['object'] is None]
    save_json(OUT / 'pins.json', p)
    (OUT / 'pins.json.sha256').write_text(pin(OUT / 'pins.json')['sha256'] + '\n')
    save_json(OUT / 'shared360_binding_receipt.json', {'status': 'EXACT_EXISTING_ACCEPTANCE_BOUND_PROFILE_STILL_HELD',
        'previous_pins_sha256': digest(old_raw), 'pins': pin(OUT / 'pins.json'),
        'accepted_prerequisite_modules': 4, 'pending_prerequisites': len(p['pending_result_modules']),
        'source_changes': 0, 'native_processes': 0, 'network_requests': 0})
    print(json.dumps({'pins': pin(OUT / 'pins.json'), 'pending_prerequisites': len(p['pending_result_modules']),
                      'native_processes': 0}, indent=2))

if __name__ == '__main__':
    main()
