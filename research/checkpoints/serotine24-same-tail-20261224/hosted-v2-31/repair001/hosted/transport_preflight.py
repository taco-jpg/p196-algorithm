#!/usr/bin/env python3
"""Read-only transport validation; no gate invocation or artifact downloads."""
import ast
import hashlib
import json
import pathlib
import re
import yaml

P = pathlib.Path(__file__).resolve().parent
ROOT = '/workspace/scratch/ee28969dc423'
OLD_OUT = ROOT + '/evidence/continuation_v2_gate'
OUT = ROOT + '/evidence/continuation_v2_repair_gate'
SOURCE = 'da454bd193ae43ec15a45625a7d56630421dac6c7296199bfe511b1075878e84'
CONTROLLER = 'f2a4d91b7c097c9188c38da5f87effc5d802e84e7a17509a79e09feca3843222'
INPUT = '4b7c3a33f23e460054ce195ee96cb0b8165374accec1b1baa2014d1a5c34436b'
ALLOWED = {
    '23c40522c67ab9f4482f0f2bebc7e962826c821a',
    'a6112c9bff52c92a1cad7277a791cf99570b9200',
    'fbb30ad534996bde6f61ea686c578a7f4384e9be',
    'dbb4565af70d90b11767f50c515aea0661fb3a01',
}

def read(name):
    path = P / name
    if not path.exists() and name.startswith('original/'):
        path = P.parent.parent / name.removeprefix('original/')
    if not path.exists() and name == 'reference/gate_required_restore_files.json':
        path = P.parent / 'gate/required_restore_files.json'
    return json.loads(path.read_text())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def functions(text):
    return {n.name: ast.get_source_segment(text, n) for n in ast.parse(text).body
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}

def validate():
    original_dir = P / 'original' if (P / 'original').is_dir() else P.parent.parent
    original = (original_dir / 'host_runner.py').read_text()
    current = (P / 'host_runner.py').read_text()
    before, after = functions(original), functions(current)
    assert before.keys() == after.keys()
    assert [k for k in before if before[k] != after[k]] == ['load_gate']
    assert after['load_gate'] == before['load_gate'].replace(
        'Original controller223 differs', 'Reviewed repair controller differs')
    unchanged = [k for k in before if before[k] == after[k]]
    ast.parse((P / 'restore.py').read_text())

    old_workflow = (original_dir / 'workflow.yml.txt').read_text()
    workflow = (P / 'workflow.yml.txt').read_text()
    assert workflow == old_workflow.replace(
        'research/checkpoints/serotine24-same-tail-20261224/hosted-v2-31',
        'research/checkpoints/serotine24-same-tail-20261224/hosted-v2-31/repair001/hosted')
    wf = yaml.safe_load(workflow)
    assert wf['permissions'] == {'actions': 'read', 'contents': 'read'}
    assert len(wf['jobs']) == 1
    steps = next(iter(wf['jobs'].values()))['steps']
    stages = [s for s in steps if re.fullmatch(r'stage\d\d', s.get('id', ''))]
    assert [s['id'] for s in stages] == ['stage%02d' % i for i in range(13)]
    for i, step in enumerate(stages):
        assert ' stage --index %d ' % i in step['run']
        assert step['if'] == '${{ success() }}'
        assert step['timeout-minutes'] == 23
    uploads = [s for s in steps if s.get('uses', '').startswith('actions/upload-artifact@')]
    assert len(uploads) == 15
    assert all(s['uses'] == 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02' for s in uploads)
    assert [s['id'] for s in steps if 'GH_TOKEN' in s.get('env', {})] == ['restore']

    old_map = read('original/input_byte_locators.json')
    locator_map = read('input_byte_locators.json')
    old_rows = {(r['module'], r['role']): r for r in old_map['required_overlay_files']}
    rows = locator_map['required_overlay_files']
    assert len(rows) == 310 and locator_map['pair_count'] == 155
    assert len({r['destination'] for r in rows}) == 310
    for r in rows:
        o = old_rows[(r['module'], r['role'])]
        assert r['destination'] == o['destination'].replace(OLD_OUT, OUT)
        for key in ['expected_bytes', 'expected_sha256', 'locator']:
            assert r[key] == o[key], (r['module'], r['role'], key)

    required = read('reference/gate_required_restore_files.json')['files']
    expected = {r['destination']: (r['expected_bytes'], r['expected_sha256']) for r in required}
    review = P / 'reference/gate_independent_review.json'
    if not review.exists():
        review = P.parent / 'gate/delta_review.json'
    expected[OUT + '/delta_review.json'] = (review.stat().st_size, sha(review))
    extra = read('checkpoint_restore_map.json')
    assert len(extra['files']) == 66
    actual = {r['destination']: (r['expected_bytes'], r['expected_sha256']) for r in extra['files']}
    assert actual == expected
    all_rows = rows + extra['files']
    assert len({r['destination'] for r in all_rows}) == 376
    used = {r['locator']['commit'] for r in all_rows if r['locator']['provider'] == 'github_repository'}
    assert used.issubset(ALLOWED)
    assert set(extra['allowed_repository_commits']) == used
    excluded = ['EightBulkAcceptedSuccessorCounterexample.lean', 'EightBulkWidthTwoActualInletPathExclusion.lean']
    assert not any(pathlib.Path(r['destination']).name in excluded for r in all_rows)
    all_providers = read('reference/provider_registry_from_reviewed_buffers.json')['files']
    providers = [p for p in all_providers if 'sha256' in p and 'bytes' in p]
    for r in extra['files']:
        assert any(p['sha256'] == r['expected_sha256'] and p['bytes'] == r['expected_bytes']
                   and p['locator'] == r['locator'] for p in providers), r['destination']
    assert sha(P / 'artifact_inventory.json') == sha(original_dir / 'artifact_inventory.json')

    manifest = read('host_manifest.json')
    assert manifest['source_sha256'] == SOURCE
    assert manifest['controller_sha256'] == CONTROLLER
    assert manifest['input_manifest_sha256'] == INPUT
    assert manifest['restored_file_count'] == 376
    assert (manifest['endpoint_count'], manifest['input_pair_count'], manifest['stage_count']) == (31, 155, 13)
    for row in manifest['host_files']:
        f = P / row['path']
        assert f.stat().st_size == row['bytes'] and sha(f) == row['sha256']
    return {
        'schema': 'p196-v2-repair001-host-transport-preflight-v1',
        'status': 'PASS_SOURCE_AND_MAP_PREFLIGHT_NATIVE_PENDING',
        'manifest_sha256': sha(P / 'host_manifest.json'),
        'source_sha256': SOURCE,
        'controller_sha256': CONTROLLER,
        'unchanged_host_functions': unchanged,
        'only_changed_host_function': 'load_gate error text',
        'accepted_input_pair_count': 155,
        'accepted_source_object_bytes_identical_to_first_hosted_run': True,
        'additional_restore_destinations': 66,
        'total_unique_restore_destinations': 376,
        'ordered_native_stage_count': 13,
        'evidence_upload_opportunities': 15,
        'repository_commits': sorted(used),
        'ignored_unrelated_provider_records_without_identity': len(all_providers) - len(providers),
        'current_destination_files_rechecked': False,
        'current_destination_note': 'This is exact source/map validation after executor reset. Actual provider bytes were checked in the original hosted run; the new hosted restore will validate every destination before native entry.',
        'native_processes_launched': 0,
        'gate_invocations': 0,
        'artifact_downloads': 0,
        'graph_queries': 0,
        'proof_credit': 0,
    }

if __name__ == '__main__':
    result = validate()
    (P / 'transport_preflight.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps(result, indent=2, sort_keys=True))
