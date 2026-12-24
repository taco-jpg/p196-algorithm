"""Audit the genuine four-module passed prefix; never run Lean or a checker."""
from pathlib import Path
import hashlib, json, re

HERE = Path(__file__).resolve().parent
E = HERE / 'evidence'
OUT = HERE / 'accepted_four'
OUT.mkdir(exist_ok=True)
sha = lambda b: hashlib.sha256(b).hexdigest()
r = json.loads((E / 'receipt.json').read_text())
p = json.loads((E / 'pins.json').read_text())
assert r['status'] == 'FAILED'
assert r['workflow_run'] == '51655665929'
assert r['workflow_commit'] == '952b59a91063237b2866ad895f769c2faa11fb11'
assert sha((E / 'receipt.json').read_bytes()) == '5796f2f7a0b8591525256b9d1f090cdb7e87fcea2a3437cfcfb135d2766c44a2'
assert r['pins_sha256'] == sha((E / 'pins.json').read_bytes())
assert r['runner_sha256'] == sha((E / 'frozen_packet/runner.py').read_bytes())
assert r['runtime_reuse']['compiler_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert r['runtime_reuse']['checker_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert len(r['steps']) == 13 and len(r['modules']) == 5
assert r['dependency_proof_compilations'] == r['dependency_replays'] == 0
pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
accepted = []
for i, (m, pin) in enumerate(zip(r['modules'][:4], p['modules'][:4])):
    module = m['module']
    assert module == pin['module']
    assert m['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and m['same_object'] is True
    source = E / 'frozen_packet' / pin['source_file']
    obj = E / 'candidate_objects' / (module.replace('.', '/') + '.olean')
    audit = E / 'frozen_packet' / pin['audit_file']
    assert sha(source.read_bytes()) == m['source_sha256'] == pin['source_sha256']
    h = sha(obj.read_bytes())
    assert all(m[k] == h for k in ['object_sha256_before_replay', 'object_sha256_after_replay', 'object_sha256_after_audit'])
    names = [pin['namespace'] + '.' + n for n in re.findall(r'^theorem\s+([^\s:(]+)', source.read_text(), re.M)]
    assert names == pin['audited_endpoints']
    assert audit.read_text() == 'import ' + module + '\n' + ''.join('#print axioms ' + n + '\n' for n in names)
    stages = []
    for suffix in ['compile', 'replay', 'imported_audit']:
        label = f'{i:02d}_{module}_{suffix}'
        ss = [s for s in r['steps'] if s['label'] == label]
        assert len(ss) == 1
        s = ss[0]
        log = E / 'logs' / (label + '.log')
        assert s['status'] == 'PASSED' and s['exit'] == 0 and s['wall_timeout'] is False
        assert s['log_sha256'] == sha(log.read_bytes())
        assert s['started_at_utc'] and s['finished_at_utc'] and s['cwd'] and s['environment']['LEAN_PATH']
        argv = s['command']
        if suffix == 'replay':
            assert len(argv) == 2 and Path(argv[0]).name == 'lean4checker' and argv[1] == module
        else:
            assert Path(argv[0]).name == 'lean' and '-j1' in argv and '-DwarningAsError=true' in argv
            assert ('-o' in argv) == (suffix == 'compile')
        if suffix == 'imported_audit':
            txt = log.read_text()
            assert not pattern.sub('', txt).strip()
            matches = list(pattern.finditer(txt))
            actual = {a[1]: [x.strip() for x in (a[2] or '').split(',') if x.strip()] for a in matches}
            assert len(matches) == len(actual) == len(names)
            assert set(actual) == set(names) and actual == m['axioms']
            assert all(set(xs) <= {'propext', 'Quot.sound', 'Classical.choice'} for xs in actual.values())
        stages.append(s)
    accepted.append({'module': module, 'source_sha256': m['source_sha256'], 'object_sha256': h,
        'object_bytes': obj.stat().st_size, 'audited_endpoints': names, 'axioms': m['axioms'], 'steps': stages})
assert sum(len(m['audited_endpoints']) for m in accepted) == 20
failure = r['steps'][-1]
assert failure['label'] == '04_P196Research13.BNineClockControl_compile' and failure['exit'] == 1
assert not (E / 'candidate_objects/P196Research13/BNineClockControl.olean').exists()
result = {'status': 'FOUR_PASSED_MODULES_IN_ORIGINAL_FAILED_RUN_INDEPENDENTLY_AUDITED',
    'source_commit': r['workflow_commit'], 'run_id': 51655665929, 'job_id': 159672289036,
    'artifact_id': 17796648271, 'artifact_sha256': 'ce39136144289d525b31cce8ee939a8d979006fd07f64c8d6d72390c83f57010',
    'original_receipt_sha256': sha((E / 'receipt.json').read_bytes()), 'original_aggregate_status': 'FAILED',
    'accepted_modules': accepted, 'accepted_module_count': 4, 'audited_endpoint_count': 20,
    'fresh_native_stages_in_this_review': 0, 'original_successful_native_stages': 12,
    'old_dependencies_reproved': 0, 'BNineClockControl_accepted': False,
    'actual_eighth_history_consumer_accepted': False, 'p196_proved_or_disproved': False}
f = OUT / 'ACCEPTANCE.json'
f.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'modules': 4, 'endpoints': 20,
    'review_receipt_sha256': sha(f.read_bytes()), 'new_native_stages': 0}))
