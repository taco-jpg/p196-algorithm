#!/usr/bin/env python3
"""Read existing hosted evidence only; start no Lean/compiler/checker process."""
import hashlib
import json
import pathlib
import re
import zipfile
from datetime import datetime, timezone

HERE = pathlib.Path(__file__).resolve().parent
E = HERE / 'evidence'
RUN = 51662260380
COMMIT = '647967ad8ad10ddb6d415e3f2d96103f3941818a'
ARTIFACT = 17798782439
ZIP_SHA = 'b5526d0c7cfdc9827a10ddceaaf761a891e7f1901a50ff15b26b1f85f2705b0f'
EXPECTED = [
    ('P196Research13.BDeltaOneExactValue',
     '595e95484dc75a82c03041d4ddd1bc776e76c261a14b945092c56fd299d54e14',
     '6d75a6f3e530b812a4f575b39c90c2d93352dc4b7d859a641fc4efb6a3249dcd', 7),
    ('P196Research13.BMiddleProjection',
     '64a709919157bd1eb19cbff6040b5d1daa5a37662ac8c4d0df7d2871974ac893',
     '9a1d84cc92588a7a4218f506d5a184f858eadec9170225e6bee605a1166ffc13', 2),
]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_text())

def axioms(text):
    rx = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    assert not rx.sub('', text).strip()
    result = {}
    for m in rx.finditer(text):
        assert m[1] not in result
        result[m[1]] = [s.strip() for s in (m[2] or '').split(',') if s.strip()]
        assert set(result[m[1]]) <= {'propext', 'Classical.choice', 'Quot.sound'}
    return result

def main():
    z = HERE / f'artifact{ARTIFACT}.zip'
    assert z.stat().st_size == 2570857 and sha(z) == ZIP_SHA
    with zipfile.ZipFile(z) as archive:
        regular = [m for m in archive.infolist() if not m.is_dir()]
        for m in regular:
            assert (E / m.filename).read_bytes() == archive.read(m)
    r, p = load(E / 'receipt.json'), load(E / 'pins.json')
    run, jobs = load(HERE / 'run.json'), load(HERE / 'jobs.json')
    assert run['id'] == RUN and run['head_sha'] == COMMIT and run['conclusion'] == 'failure'
    assert any(j['id'] == 159694121947 and j['conclusion'] == 'failure' for j in jobs['jobs'])
    assert r['workflow_run'] == str(RUN) and r['workflow_commit'] == COMMIT
    assert r['status'] == 'FAILED' and not r['all_requested_module_gates_passed']
    assert r['error'] == 'ValueError: 02_P196Research13.BMiddleActual_compile: actual native process did not pass'
    assert r['runner_sha256'] == sha(E / 'frozen_packet/runner.py') == 'f6d7872a7636c9ba790b9b562d79ccdf0cd153bb3878e79d9794b258d0de68e5'
    assert r['pins_sha256'] == sha(E / 'pins.json') == 'edfb4374059c5906ac86e16b46703ccde890c376104479b8c71f8f507eb9a084'
    for relative, expected in p['prepared_files'].items():
        assert sha(E / 'frozen_packet' / relative) == expected
    assert r['runtime_reuse']['checker_sha256'] == p['runtime']['checker_sha256']
    assert r['runtime_reuse']['compiler_sha256'] == p['runtime']['compiler_sha256']
    assert r['runtime_reuse']['checker_source_commit'] == p['runtime']['checker_source_commit']
    assert r['dependency_proof_compilations'] == r['dependency_replays'] == 0
    assert not r['ledger_created_or_modified'] and not r['canonical_whole_project_pass']
    assert r['accepted_fullword_native_stages_repeated'] == 0
    assert r['proof_module_compilations'] == r['mathematical_module_replays'] == r['imported_audit_compilations'] == 2
    assert r['native_processes_started'] == len(r['steps']) == 7
    results = []
    for index, (module, source_sha, object_sha, count) in enumerate(EXPECTED):
        row, state = p['modules'][index], r['modules'][index]
        assert row['module'] == state['module'] == module
        source = E / 'frozen_packet' / row['source_file']
        obj = E / 'candidate_objects' / (module.replace('.', '/') + '.olean')
        assert sha(source) == row['source_sha256'] == state['source_sha256'] == source_sha
        assert sha(obj) == state['object_sha256_before_replay'] == state['object_sha256_after_replay'] == state['object_sha256_after_audit'] == object_sha
        assert state['same_object'] and state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
        assert state['compile_mode'] == 'fresh_compile' and state['compile_status'] == 'FRESH_COMPILE_PASSED'
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', source.read_text())
        endpoints = row['audited_endpoints']
        assert len(endpoints) == count
        assert endpoints == [module + '.' + name for name in re.findall(r'^theorem\s+([^\s:(]+)', source.read_text(), re.M)]
        expected_audit = 'import ' + module + '\n' + ''.join('#print axioms ' + name + '\n' for name in endpoints)
        assert (E / 'frozen_packet' / row['audit_file']).read_text() == expected_audit
        steps = r['steps'][3 * index:3 * index + 3]
        for stage, step in zip(['compile', 'replay', 'imported_audit'], steps):
            assert step['label'] == f'{index:02d}_{module}_{stage}'
            assert step['status'] == 'PASSED' and step['exit'] == 0 and not step['wall_timeout']
            log = E / 'logs' / (step['label'] + '.log')
            assert sha(log) == step['log_sha256']
            assert step['limits'] == p['resource_limits']
            assert step['pid'] > 0 and step['cwd'] and step['environment']['LEAN_PATH']
            assert datetime.fromisoformat(step['started_at_utc']) <= datetime.fromisoformat(step['finished_at_utc'])
            if stage == 'replay':
                assert len(step['command']) == 2 and step['command'][1] == module
                assert step['command'][0].endswith('/lean4checker')
            else:
                assert '-j1' in step['command'] and '-DwarningAsError=true' in step['command']
            if stage == 'imported_audit':
                findings = axioms(log.read_text())
                assert set(findings) == set(endpoints) and findings == state['axioms']
        results.append({'module': module, 'status': state['status'], 'source_sha256': source_sha,
                        'object_sha256': object_sha, 'source_file': str(source.relative_to(HERE)),
                        'object_file': str(obj.relative_to(HERE)), 'object_bytes': obj.stat().st_size,
                        'audited_endpoints': endpoints, 'axioms': state['axioms'], 'steps': steps})
    failed = r['steps'][-1]
    assert failed['label'] == '02_P196Research13.BMiddleActual_compile' and failed['exit'] == 1
    failed_log = E / 'logs' / (failed['label'] + '.log')
    assert sha(failed_log) == failed['log_sha256'] == 'e9546a9907ca8ce9c6518c9c16053812036cdd335eb755a1768e3ae55b2ba757'
    assert "unexpected identifier; expected '}'" in failed_log.read_text()
    assert not (E / 'candidate_objects/P196Research13/BMiddleActual.olean').exists()
    out = {'schema': 'p196-r13-exactvalue-projection-accepted-subresults-v1',
           'reviewed_at_utc': datetime.now(timezone.utc).isoformat(), 'review_command': 'python3 review_evidence.py',
           'review_script_sha256': sha(pathlib.Path(__file__)), 'review_native_processes_started': 0,
           'original_run': RUN, 'original_commit': COMMIT, 'artifact_id': ARTIFACT,
           'zip_sha256': ZIP_SHA, 'original_regular_zip_members_checked': len(regular),
           'original_receipt_sha256': sha(E / 'receipt.json'), 'original_aggregate_status': 'FAILED',
           'whole_project_pass': False, 'P196_resolved': False, 'accepted_modules': results,
           'original_failed_last_stage': failed, 'accepted_prior_FullWord': r['accepted_fullword'],
           'accepted_proof_stages_repeated_by_review': 0,
           'runtime_reuse': r['runtime_reuse'], 'publication_scope': 'Two newly accepted modules; complete failed artifact retained unchanged.'}
    (HERE / 'accepted_subresults.json').write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps({'status': 'EVIDENCE_REVIEW_PASSED', 'accepted_modules': 2, 'public_endpoints': 9,
                      'original_aggregate_status': 'FAILED', 'native_processes_started': 0,
                      'receipt_sha256': sha(HERE / 'accepted_subresults.json')}))

if __name__ == '__main__':
    main()
