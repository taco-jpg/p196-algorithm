"""Data-only independent inspection of the original failed gate."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re, zipfile

p = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()
ex = json.loads((p/'extraction_receipt.json').read_text())
zb = (p/'artifact17811735655.zip').read_bytes()
assert len(zb) == 7169988
assert sha(zb) == ex['zip_sha256'] == '9f85688bede53f27eac44c6e4c15354b2ef053c5e11271ed6f4aca1417839e84'
extracted = 0
with zipfile.ZipFile(p/'artifact17811735655.zip') as z:
    assert len(ex['members']) == len(z.namelist()) == 467
    assert {x['path'] for x in ex['members']} == set(z.namelist())
    for x in ex['members']:
        b = z.read(x['path'])
        assert len(b) == x['bytes'] and sha(b) == x['sha256'], x['path']
        if x['extracted']:
            assert (p/'evidence'/x['path']).read_bytes() == b
            extracted += 1
    raw = z.read('receipt.json'); r = json.loads(raw)
    assert sha(raw) == 'a5d98661be1d98148ba12694b01b676f91e9767431d8226538dccbaa5e25e951'
    assert r['status'] == 'FAILED' and r['workflow_run'] == '51691883935'
    assert r['workflow_commit'] == '1268a53b5c781a4727255ad7fc3e87cf37d551cd'
    assert r['native_processes_started'] == 3
    assert [r[k] for k in ['dependency_count','accepted_research_dependency_count','accepted_phase_dependency_count','accepted_sharp_guard_dependency_count']] == [93,68,7,1]
    assert r['required_original93_closure_bound'] and r['original_job_provenance_only_dependencies'] == []
    for k in ['dependency_proof_compilations','dependency_replays','accepted_phase_native_stages_repeated','accepted_research_native_stages_repeated','accepted_sharp_guard_native_stages_repeated']:
        assert r[k] == 0, k
    pb = z.read('pins.json'); pins = json.loads(pb)
    assert sha(pb) == r['pins_sha256'] == '303ab498d9f07cb7570d877caab28ec8b7a50a81a8e7280c8bfa9968f3f22ee7'
    assert r['runner_sha256'] == 'b7c7913c16246bf230e93f7f9bbffb169e63cf8e780a2d3571a312b595e608eb'
    assert len(pins['modules']) == 21 and sum(len(m['audited_endpoints']) for m in pins['modules']) == 43
    for m in pins['modules']:
        for k in ['source','audit']:
            b = z.read('frozen_packet/'+m[k+'_file'])
            assert sha(b) == m[k+'_sha256'] and len(b) == m[k+'_bytes']
    assert len(r['modules']) == 1
    m = r['modules'][0]; name = 'P196Research13.BDeltaOneFourteenthProfiles'
    assert m['module'] == name and m['status'] == 'STARTING'
    assert m['source_sha256'] == 'a8a084ecf4c3ee3a5737fe36504a96ccc3f078f7648af2cf869ff1571eee94d3'
    obj = z.read('candidate_objects/P196Research13/BDeltaOneFourteenthProfiles.olean')
    assert len(obj) == 203224
    assert sha(obj) == m['object_sha256_before_replay'] == m['object_sha256_after_replay'] == '8be391d63910d1472edf568bda54e6c8789487f71a8739b009505b560a8f4053'
    assert len(r['steps']) == 3
    steps = []
    for s, suffix, code in zip(r['steps'],['compile','replay','imported_audit'],[0,0,1]):
        assert s['label'] == '00_'+name+'_'+suffix and s['exit'] == code and not s['wall_timeout']
        assert s['limits'] == {'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
        log = z.read('logs/'+s['label']+'.log'); assert sha(log) == s['log_sha256']
        if suffix == 'replay':
            assert s['command'][-1] == name and s['command'][0].endswith('/lean4checker')
        else:
            assert '-DwarningAsError=true' in s['command'] and '-j1' in s['command']
        steps.append({k:s[k] for k in ['label','exit','command','log_sha256','seconds']})
    rt = r['runtime_reuse']
    assert rt['compiler_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    assert rt['checker_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    assert not rt['runtime_rebuilt'] and not rt['checker_rebuilt']
    audit = z.read('frozen_packet/'+pins['modules'][0]['audit_file']).decode()
    log = z.read('logs/00_'+name+'_imported_audit.log').decode()
    assert re.findall(r'error: unused variable `([^`]+)`',log) == ['ha','hL','hp']
    assert log.count('error:') == 3
    assert len(re.findall(r'^example\s*:',audit,re.M)) == len(re.findall(r'^#print axioms\s+',audit,re.M)) == 3

out = {'status':'ORIGINAL_COMPILE_REPLAY_PASSED_IMPORTED_AUDIT_FAILED_CONFIRMED',
       'reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
       'original_commit':r['workflow_commit'],'original_run':51691883935,'artifact':17811735655,
       'zip_sha256':sha(zb),'raw_receipt_sha256':sha(raw),'original_aggregate_status':'FAILED',
       'members_rehashed':467,'extracted_compared':extracted,'frozen_sources':21,'endpoint_types':43,
       'source_sha256':m['source_sha256'],'object_sha256':sha(obj),'object_bytes':len(obj),
       'same_object_before_after_replay':True,'post_failed_audit_object_hash_recorded':False,
       'original_stages':steps,'accepted_stage_count':2,'fully_accepted_modules':0,
       'repair_scope':'Reuse the exact original compile/replay object; repair and run its audit only. Other twenty modules remain unrun.',
       'new_native_processes':0,'new_graph_queries':0,'P196_verdict':'UNRESOLVED'}
dest = p/'root_original_partial_review.json'; dest.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'review_sha256':sha(dest.read_bytes()),'members':467,'accepted_stages':2,'accepted_modules':0}))
