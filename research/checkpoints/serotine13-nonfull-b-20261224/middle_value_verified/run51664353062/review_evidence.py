#!/usr/bin/env python3
"""Read genuine hosted evidence only. No Lean/compiler/checker process."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import zipfile

HERE = Path(__file__).resolve().parent
E = HERE / 'evidence'
RUN = 51664353062
COMMIT = 'cc43c239cf8ebe4d8c3ced3bfa6d2dd93efb39f8'
MODULE = 'P196Research13.BMiddleActual'
SOURCE_SHA = '318b662ffacd6ec80e5620960a2da22448ea38775a2bd18fa662d382369308fe'
ENDPOINT = MODULE + '.actual_B_middle_contract'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_text())

def axioms(text):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    assert not pattern.sub('', text).strip()
    out = {}
    for m in pattern.finditer(text):
        assert m[1] not in out
        out[m[1]] = [s.strip() for s in (m[2] or '').split(',') if s.strip()]
        assert set(out[m[1]]) <= {'propext', 'Classical.choice', 'Quot.sound'}
    return out

def main():
    meta = load(HERE / 'artifact_metadata.json')['artifacts']
    assert len(meta) == 1
    meta = meta[0]
    archive = HERE / ('artifact' + str(meta['id']) + '.zip')
    assert archive.stat().st_size == meta['size_in_bytes'] == 2169299
    assert 'sha256:' + sha(archive) == meta['digest']
    assert sha(archive) == '59da7e147878f7ed7050e3e60f53d7c8ada569d11c89b0a2192d6c7370a84e23'
    with zipfile.ZipFile(archive) as z:
        members = [m for m in z.infolist() if not m.is_dir()]
        for m in members:
            assert (E / m.filename).read_bytes() == z.read(m)
    run, r, p = load(HERE / 'run.json'), load(E / 'receipt.json'), load(E / 'pins.json')
    assert run['id'] == RUN and run['head_sha'] == COMMIT and run['conclusion'] == 'success'
    assert r['workflow_run'] == str(RUN) and r['workflow_commit'] == COMMIT and r['workflow_attempt'] == '1'
    assert r['status'] == 'ACTUAL196_PADDED_MIDDLE_CONTRACT_GATES_PASSED'
    assert r['all_requested_module_gates_passed'] and r['actual196_middle_contract_verified']
    assert not r['canonical_whole_project_pass'] and not r['p196_proved_or_disproved']
    assert r['runner_sha256'] == sha(E / 'frozen_packet/runner.py') == 'da2c360bcb8bedc1a6c38f11d6b995b713f6089e7f681f1d83242a6b1bba5d63'
    assert r['pins_sha256'] == sha(E / 'pins.json') == '43b9dbc61a177a2b778bb27ab5c435821c6b2474da1f924fb9a0e3ab0578798e'
    for name, expected in p['prepared_files'].items():
        assert sha(E / 'frozen_packet' / name) == expected
    assert len(r['modules']) == len(p['modules']) == 1 and len(r['steps']) == 3
    assert r['native_processes_started'] == 3
    assert r['proof_module_compilations'] == r['mathematical_module_replays'] == r['imported_audit_compilations'] == 1
    assert r['dependency_proof_compilations'] == r['dependency_replays'] == 0
    assert r['accepted_research_native_stages_repeated'] == r['accepted_exact_value_stages_repeated'] == 0
    assert r['prior_compilations_reused'] == len(r['accepted_research_objects']) == 2
    assert r['latest_failure_binding']['original_aggregate_status'] == 'FAILED'
    assert r['latest_failure_binding']['artifact_download_verified']
    assert r['latest_failure_binding']['run_id'] == 51662260380
    for row in p['accepted_research_modules']:
        original = next(x for x in r['accepted_research_objects'] if x['module'] == row['module'])
        assert original['source_sha256'] == row['source_sha256'] and original['object_sha256'] == row['object_sha256']
        assert original['current_native_stages'] == 0
        assert original['original_module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
    target, state = p['modules'][0], r['modules'][0]
    source = E / 'frozen_packet' / target['source_file']
    obj = E / 'candidate_objects/P196Research13/BMiddleActual.olean'
    assert target['module'] == state['module'] == MODULE
    assert sha(source) == target['source_sha256'] == state['source_sha256'] == SOURCE_SHA
    assert sha(obj) == state['object_sha256_before_replay'] == state['object_sha256_after_replay'] == state['object_sha256_after_audit']
    assert state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and state['same_object']
    assert state['compile_mode'] == 'fresh_compile' and state['compile_status'] == 'FRESH_COMPILE_PASSED'
    assert target['audited_endpoints'] == [ENDPOINT]
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', source.read_text())
    assert (E / 'frozen_packet' / target['audit_file']).read_text() == 'import ' + MODULE + '\n#print axioms ' + ENDPOINT + '\n'
    for phase, stage in zip(['compile', 'replay', 'imported_audit'], r['steps']):
        assert stage['label'] == '00_' + MODULE + '_' + phase
        assert stage['exit'] == 0 and stage['status'] == 'PASSED' and not stage['wall_timeout']
        assert stage['limits'] == p['resource_limits']
        assert stage['pid'] > 0 and stage['cwd'] and stage['environment']['LEAN_PATH']
        assert datetime.fromisoformat(stage['started_at_utc']) <= datetime.fromisoformat(stage['finished_at_utc'])
        log = E / 'logs' / (stage['label'] + '.log')
        assert sha(log) == stage['log_sha256']
        if phase == 'replay':
            assert len(stage['command']) == 2 and stage['command'][0].endswith('/lean4checker') and stage['command'][1] == MODULE
        else:
            assert '-j1' in stage['command'] and '-DwarningAsError=true' in stage['command']
        if phase == 'imported_audit':
            assert axioms(log.read_text()) == state['axioms'] and set(state['axioms']) == {ENDPOINT}
    for key in ['checker_sha256', 'compiler_sha256', 'checker_source_commit']:
        assert r['runtime_reuse'][key] == p['runtime'][key]
    out = {'schema': 'p196-r13-final-middle-accepted-v1', 'reviewed_at_utc': datetime.now(timezone.utc).isoformat(),
           'review_command': 'python3 review_evidence.py', 'review_script_sha256': sha(Path(__file__)),
           'review_native_processes_started': 0, 'original_run': RUN, 'original_commit': COMMIT,
           'artifact_id': meta['id'], 'artifact_zip_sha256': sha(archive),
           'all_regular_archive_members_checked': len(members), 'original_receipt_sha256': sha(E / 'receipt.json'),
           'module': MODULE, 'status': state['status'], 'source_sha256': SOURCE_SHA,
           'object_sha256': sha(obj), 'object_bytes': obj.stat().st_size, 'public_endpoints': [ENDPOINT],
           'axioms': state['axioms'], 'steps': r['steps'], 'accepted_dependencies': r['accepted_research_objects'],
           'original_failure_preserved': r['latest_failure_binding'], 'runtime_reuse': r['runtime_reuse'],
           'whole_project_pass': False, 'P196_resolved': False}
    (HERE / 'accepted_final_middle.json').write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps({'status': 'EVIDENCE_REVIEW_PASSED', 'module': MODULE, 'object_sha256': sha(obj),
                      'native_processes_started_by_review': 0, 'acceptance_sha256': sha(HERE / 'accepted_final_middle.json')}))

if __name__ == '__main__':
    main()
