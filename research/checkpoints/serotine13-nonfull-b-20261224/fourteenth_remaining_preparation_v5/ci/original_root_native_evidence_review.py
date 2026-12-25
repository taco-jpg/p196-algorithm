"""Independent original-data review. Executes no Lean, replay, or search."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re, zipfile

root = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()
norm = lambda s: re.sub(r'\s+', '', s)
archive = root / 'artifact17813333648.zip'
assert archive.stat().st_size == 10382055
assert sha(archive.read_bytes()) == '144264456c326b0cb3225b7986f03c0531df878dffd330fa952f5e9231673f6e'
ex = json.loads((root / 'extraction_receipt.json').read_text())
run = json.loads((root / 'run_metadata.json').read_text())
assert run['id'] == 51696656971 and run['run_attempt'] == 1
assert run['status'] == 'completed' and run['conclusion'] == 'failure'
assert run['head_sha'] == 'ea9dd1b9815c350adf361067cbbb084b3aa4b789'
compared = 0
with zipfile.ZipFile(archive) as z:
    assert len(z.namelist()) == len(set(z.namelist())) == len(ex['members']) == 535
    assert set(z.namelist()) == {x['path'] for x in ex['members']}
    for item in ex['members']:
        b = z.read(item['path'])
        assert len(b) == item['bytes'] and sha(b) == item['sha256']
        if item['extracted']:
            assert b == (root / 'evidence' / item['path']).read_bytes()
            compared += 1
    rb = z.read('receipt.json'); r = json.loads(rb)
    pb = z.read('pins.json'); p = json.loads(pb)
    assert sha(rb) == '5e7ab406b80ccc8338866afa26512e14fdd7be4fcc05222b52d8a926cc53b19d'
    assert sha(pb) == r['pins_sha256'] == 'bede2a6a7a6b4f0fff641e196cf170816be3c4421f742887fc12210145cbbf46'
    assert r['workflow_commit'] == run['head_sha'] and str(r['workflow_run']) == str(run['id'])
    assert r['status'] == 'FAILED' and not r['all_requested_module_gates_passed']
    assert r['native_processes_started'] == len(r['steps']) == 25
    assert len(p['modules']) == 18 and sum(len(x['audited_endpoints']) for x in p['modules']) == 35
    assert len(r['modules']) == 9 and r['exact_transitive_dependency_count'] == 172
    assert sha(z.read('frozen_packet/runner.py')) == r['runner_sha256'] == '8e16fd38cc064794cbd3202c77f4746aaf7744d195f188e6a0adc0a06b56437f'
    for key in ['dependency_proof_compilations', 'dependency_replays', 'accepted_research_native_stages_repeated',
                'accepted_phase_native_stages_repeated', 'accepted_sharp_guard_native_stages_repeated',
                'accepted_fourteenth_prefix_native_stages_repeated']:
        assert r[key] == 0, key
    assert r['runtime_reuse']['compiler_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    assert r['runtime_reuse']['checker_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    assert not r['runtime_reuse']['runtime_rebuilt'] and not r['runtime_reuse']['checker_rebuilt']
    stages = []
    for i, st in enumerate(r['steps']):
        phase = ['compile', 'replay', 'imported_audit'][i % 3]
        module = p['modules'][i // 3]['module']
        assert st['label'] == f'{i // 3:02d}_{module}_{phase}'
        assert st['exit'] == (1 if i == 24 else 0) and not st['wall_timeout']
        assert st['status'] == ('FAILED' if i == 24 else 'PASSED')
        assert st['limits'] == {'address_space_bytes': 8589934592, 'cpu_seconds': 1200, 'kernel_processes': 1, 'wall_seconds': 1200}
        assert all(st['environment'][k] == '1' for k in ['KERNEL_REPLAY_BATCH_SIZE', 'KERNEL_REPLAY_JOBS', 'LEAN_NUM_THREADS'])
        cmd = st['command']
        if phase == 'replay':
            assert len(cmd) == 2 and Path(cmd[0]).name == 'lean4checker' and cmd[1] == module
        else:
            assert Path(cmd[0]).name == 'lean' and '-j1' in cmd and '-DwarningAsError=true' in cmd
            assert ('-o' in cmd) == (phase == 'compile')
        log = z.read('logs/' + st['label'] + '.log')
        assert sha(log) == st['log_sha256']
        stages.append({k: st[k] for k in ['label', 'command', 'exit', 'log_sha256', 'seconds']})
    accepted = []
    for i, state in enumerate(r['modules'][:8]):
        pin = p['modules'][i]
        assert pin['module'] == state['module'] and state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
        sb = z.read('frozen_packet/' + pin['source_file'])
        ab = z.read('frozen_packet/' + pin['audit_file'])
        ob = z.read('candidate_objects/' + state['module'].replace('.', '/') + '.olean')
        assert len(sb) == pin['source_bytes'] and sha(sb) == pin['source_sha256'] == state['source_sha256']
        assert len(ab) == pin['audit_bytes'] and sha(ab) == pin['audit_sha256']
        assert state['same_object']
        assert all(r['steps'][3*i+j]['exit'] == 0 for j in range(3))
        assert sha(ob) == state['object_sha256_before_replay'] == state['object_sha256_after_replay'] == state['object_sha256_after_audit']
        s, a = sb.decode(), ab.decode()
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', s)
        source_types = re.findall(r'^theorem\s+(\S+)\s*([\s\S]*?)\s*:=', s, re.M)
        audit_types = re.findall(r'^example\b\s*([\s\S]*?)\s*:=', a, re.M)
        assert len(source_types) == len(audit_types) == len(pin['audited_endpoints'])
        assert all(norm(t) == norm(u) for (_, t), u in zip(source_types, audit_types))
        names = [pin['namespace'] + '.' + n for n, _ in source_types]
        assert names == pin['audited_endpoints']
        assert re.findall(r'^#print axioms\s+(\S+)\s*$', a, re.M) == names
        log = z.read('logs/' + r['steps'][3*i+2]['label'] + '.log').decode()
        axpattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
        assert not axpattern.sub('', log).strip()
        axioms = {m[1]: [v.strip() for v in (m[2] or '').split(',') if v.strip()] for m in axpattern.finditer(log)}
        assert axioms == state['axioms'] and set(axioms) == set(names)
        assert all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in axioms.values())
        accepted.append({'module': pin['module'], 'source_sha256': sha(sb), 'object_sha256': sha(ob),
                         'object_bytes': len(ob), 'audit_sha256': sha(ab), 'endpoint_count': len(names),
                         'full_types_equal_after_whitespace_normalization': True})
    assert sum(x['endpoint_count'] for x in accepted) == 14
    fail = r['modules'][-1]
    assert fail['status'] == 'STARTING'
    assert fail['module'] == 'P196Research13.BFourteenthComplementaryGrowthPrefix'
    assert fail['source_sha256'] == 'bbf29545a5efe1657ab50ab13394e117c57babe643463c980fe393356cc072bc'
    fail_log = z.read('logs/' + r['steps'][-1]['label'] + '.log')
    assert fail_log.decode().strip() == 'INTERNAL PANIC: out of memory'
    assert r['steps'][-1]['sampled_peak_rss_kib'] == 7991652
out = {'status': 'EIGHT_MODULE_FOURTEEN_ENDPOINT_ORIGINAL_ACCEPTANCE_CONFIRMED',
       'reviewed_at_utc': datetime.now(timezone.utc).isoformat(), 'source_commit': run['head_sha'],
       'run': run['id'], 'artifact': 17813333648, 'aggregate_status': 'FAILED',
       'zip_sha256': sha(archive.read_bytes()), 'raw_receipt_sha256': sha(rb),
       'members_rehashed': 535, 'extracted_members_compared': compared,
       'accepted_modules': accepted, 'accepted_endpoints': 14, 'full_type_comparisons': 14,
       'passed_native_stages': 24, 'failed_native_stages': 1, 'stages': stages,
       'failure': {'module': fail['module'], 'source_sha256': fail['source_sha256'],
                   'observed_diagnostic': 'INTERNAL PANIC: out of memory',
                   'failing_declaration': 'UNKNOWN', 'sampled_peak_rss_kib': 7991652,
                   'log_sha256': sha(fail_log)},
       'remaining_modules': 10, 'remaining_endpoints': 21,
       'new_native_processes': 0, 'P196_verdict': 'UNRESOLVED'}
dest = root / 'root_native_evidence_review.json'
dest.write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps({'status': out['status'], 'receipt_sha256': sha(dest.read_bytes()),
                  'accepted_modules': 8, 'accepted_endpoints': 14, 'new_native': 0}))
