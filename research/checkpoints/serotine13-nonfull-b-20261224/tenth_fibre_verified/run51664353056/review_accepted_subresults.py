#!/usr/bin/env python3
"""Independent audit of already executed stages; no native proof or network call."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import zipfile

HERE = Path(__file__).resolve().parent
E = HERE / 'evidence'
RUN = 51664353056
COMMIT = 'cc43c239cf8ebe4d8c3ced3bfa6d2dd93efb39f8'
EXPECTED = [
    ('BDeltaOneTenthProfiles', '27f9c5c49452756942a8f4db91388e9a55dafabf2a309604894df0efdf9b65b3',
     'fcd0dfab78e88c49523d22b54ebbda8a420396207b770edb6ddaae6bdec1643d', 4),
    ('BDeltaOneTenthClock', '760870b74512fd3621897328b3a848f2e223e2f586757a11c2892edab548680c',
     '6ef1e117afa917cfa373ba4425738e53c1ae5704856552843e7bc8d47a270bf9', 1),
    ('BTenthFibreCore', '9f15d1be13688341c370bc1f4644a2c766207759112d73cd23e5b4c5d0e102eb',
     'e7790fc26398efa5bda5c11a2e552a93f79ae8bec4c73a21501304c62aceff8c', 7),
]

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def load(p):
    return json.loads(p.read_text())

def parse(text):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    assert not pattern.sub('', text).strip()
    out = {}
    for m in pattern.finditer(text):
        assert m[1] not in out
        out[m[1]] = [s.strip() for s in (m[2] or '').split(',') if s.strip()]
        assert set(out[m[1]]) <= {'propext', 'Classical.choice', 'Quot.sound'}
    return out

def main():
    archive = HERE / 'artifact17799987556.zip'
    meta = load(HERE / 'artifact_metadata.json')
    assert len(meta) == 1 and meta[0]['id'] == 17799987556
    assert sha(archive) == 'e950ef7792ff3bb1aa957a4f16b1da418d240821846dca746304cba91340aa02'
    assert 'sha256:' + sha(archive) == meta[0]['digest']
    assert archive.stat().st_size == meta[0]['size_in_bytes'] == 2998221
    with zipfile.ZipFile(archive) as z:
        files = [m for m in z.infolist() if not m.is_dir()]
        for m in files:
            assert (E / m.filename).read_bytes() == z.read(m)
    run = load(HERE / 'run_metadata.json')
    assert run['id'] == RUN and run['head_sha'] == COMMIT and run['conclusion'] == 'failure'
    jobs = load(HERE / 'jobs_metadata.json')
    assert any(j['id'] == 159701030594 and j['conclusion'] == 'failure' for j in jobs)
    r, p = load(E / 'receipt.json'), load(E / 'pins.json')
    assert r['workflow_run'] == str(RUN) and r['workflow_commit'] == COMMIT and r['workflow_attempt'] == '1'
    assert r['status'] == 'FAILED' and not r['all_requested_module_gates_passed']
    assert r['phase'] == '03_P196Research13.BTenthFibreActual_compile'
    assert r['error'] == 'ValueError: ' + r['phase'] + ': actual native process did not pass'
    assert r['runner_sha256'] == sha(E / 'frozen_packet/runner.py') == '000aa6af8a38ebb564fb1a23b068d70d6e0aad5f8942279e6818d62138199291'
    assert r['pins_sha256'] == sha(E / 'pins.json') == '459b6a0cd6b956c71a7c666d8ebf49db8ed882fbee7eaa8ebc6d66e6443adf98'
    for relative, expected in p['prepared_files'].items():
        assert sha(E / 'frozen_packet' / relative) == expected
    assert r['native_processes_started'] == len(r['steps']) == 10
    assert r['proof_module_compilations'] == r['mathematical_module_replays'] == r['imported_audit_compilations'] == 3
    assert r['prior_compilations_reused'] == 48 and r['accepted_research_native_stages_repeated'] == 0
    assert r['dependency_proof_compilations'] == r['dependency_replays'] == 0
    assert not r['ledger_created_or_modified'] and not r['canonical_whole_project_pass']
    results = []
    for i, (name, source_hash, object_hash, count) in enumerate(EXPECTED):
        module = 'P196Research13.' + name
        target, state = p['modules'][i], r['modules'][i]
        source = E / 'frozen_packet' / target['source_file']
        obj = E / 'candidate_objects/P196Research13' / (name + '.olean')
        assert target['module'] == state['module'] == module
        assert sha(source) == source_hash == target['source_sha256'] == state['source_sha256']
        assert sha(obj) == object_hash == state['object_sha256_before_replay'] == state['object_sha256_after_replay'] == state['object_sha256_after_audit']
        assert state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and state['same_object']
        assert state['compile_mode'] == 'fresh_compile' and state['compile_status'] == 'FRESH_COMPILE_PASSED'
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', source.read_text())
        names = [module + '.' + n for n in re.findall(r'^theorem\s+([^\s:(]+)', source.read_text(), re.M)]
        assert names == target['audited_endpoints'] and len(names) == count
        audit = E / 'frozen_packet' / target['audit_file']
        assert audit.read_text() == 'import ' + module + '\n' + ''.join('#print axioms ' + n + '\n' for n in names)
        steps = r['steps'][3 * i:3 * i + 3]
        for phase, step in zip(['compile', 'replay', 'imported_audit'], steps):
            assert step['label'] == f'{i:02d}_' + module + '_' + phase
            assert step['status'] == 'PASSED' and step['exit'] == 0 and not step['wall_timeout']
            assert step['limits'] == p['resource_limits']
            assert step['pid'] > 0 and step['cwd'] and step['environment']['LEAN_PATH']
            assert datetime.fromisoformat(step['started_at_utc']) <= datetime.fromisoformat(step['finished_at_utc'])
            log = E / 'logs' / (step['label'] + '.log')
            assert sha(log) == step['log_sha256']
            if phase == 'replay':
                assert len(step['command']) == 2 and step['command'][0].endswith('/lean4checker') and step['command'][1] == module
            else:
                assert '-j1' in step['command'] and '-DwarningAsError=true' in step['command']
            if phase == 'imported_audit':
                assert parse(log.read_text()) == state['axioms'] and set(state['axioms']) == set(names)
        results.append({'module': module, 'status': state['status'], 'source_sha256': source_hash,
                        'object_sha256': object_hash, 'object_bytes': obj.stat().st_size,
                        'public_endpoints': names, 'axioms': state['axioms'], 'steps': steps})
    failed = r['steps'][-1]
    assert failed['label'] == r['phase'] and failed['exit'] == 1 and failed['status'] == 'FAILED'
    assert failed['log_sha256'] == sha(E / 'logs' / (failed['label'] + '.log'))
    assert r['modules'][3]['status'] == 'STARTING'
    assert not (E / 'candidate_objects/P196Research13/BTenthFibreActual.olean').exists()
    for key in ['checker_sha256', 'compiler_sha256', 'checker_source_commit']:
        assert r['runtime_reuse'][key] == p['runtime'][key]
    out = {'schema': 'p196-r13-tenth-fibre-three-accepted-subresults-v1',
           'status': 'EVIDENCE_REVIEW_PASSED', 'reviewed_at_utc': datetime.now(timezone.utc).isoformat(),
           'review_command': 'python3 review_accepted_subresults.py', 'review_script_sha256': sha(Path(__file__)),
           'review_native_processes_started': 0, 'original_run': RUN, 'original_commit': COMMIT,
           'artifact_id': 17799987556, 'artifact_zip_sha256': sha(archive),
           'all_regular_archive_members_checked': len(files), 'original_receipt_sha256': sha(E / 'receipt.json'),
           'original_aggregate_status': 'FAILED', 'accepted_modules': results,
           'accepted_public_endpoint_count': 12, 'original_failed_stage': failed,
           'unaccepted_module': 'P196Research13.BTenthFibreActual',
           'accepted_native_stages_repeated': 0, 'runtime_reuse': r['runtime_reuse'],
           'control_seeds_are_actual196_membership_witnesses': False,
           'whole_project_pass': False, 'P196_resolved': False}
    (HERE / 'accepted_three_subresults.json').write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps({'status': out['status'], 'accepted_modules': 3, 'accepted_endpoints': 12,
                      'original_aggregate_status': 'FAILED', 'native_processes_started': 0,
                      'receipt_sha256': sha(HERE / 'accepted_three_subresults.json')}))

if __name__ == '__main__':
    main()
