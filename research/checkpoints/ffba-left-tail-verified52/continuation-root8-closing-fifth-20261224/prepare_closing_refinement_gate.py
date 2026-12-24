from pathlib import Path
import datetime, hashlib, json, os, re, tempfile

W = Path('/workspace/scratch/ffba608bf883')
B = Path('/dev/shm/p196_ffba_library9_recovery_7k_ut2np')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
imports = lambda p: [n for n in re.findall(r'^import\s+(\S+)', Path(p).read_text(), re.M) if n.startswith('P196.')]
origin = Path('/tmp/p196_root8_fifth_lkafckz3/preflight.json')
assert sha(origin) == '9d692e06548c488e0f1c88a32135b8297967bddc3f38ebfe2e1370ee0554b37b'
deps = json.loads(origin.read_text())['dependencies']
assert len(deps) == 142
frozen = W/'provenance/returning_import_228994e4/RETURNING_FROZEN_MANIFEST.json'
assert sha(frozen) == 'fb86be33b91ea6a07f528be14e2416d53ce57d0eebcb58ab28044965c438f428'
fm = json.loads(frozen.read_text())
reuse = Path('/tmp/p196_root8_fifth_lkafckz3/phase226_refinement_dependency_reuse.json')
assert sha(reuse) == 'bc120a2b681b25866940063b1e8b14b09588eb3cec479977fc5090ca1af8b9ab'
rd = json.loads(reuse.read_text())
intake = B/'accepted_ci_intake/accepted_ci_intake_receipt.json'
assert sha(intake) == 'cc1c0b26fce504b7014ad3c67372af2a80d468a61f1d26416458d0e20d8050c6'
ci = json.loads(intake.read_text())
review = B/'root_eight_closing_fifth_refinement_review/review.json'
assert sha(review) == 'ce0294e85c6efe5dd9bc9ceebf16617d2710aa9fb60e1630cae5738cf2a2983b'
root = Path(tempfile.mkdtemp(prefix='p196_root8_closing_refinement_', dir='/tmp'))
ev = root/'evidence'
ev.mkdir()
evidence = {}

def save_evidence(p):
    p = Path(p)
    h = sha(p)
    q = ev/(h+'_'+p.name)
    q.write_bytes(p.read_bytes())
    assert sha(q) == h
    evidence[str(p)] = {'path':str(q), 'sha256':h}

for p in [origin, frozen, reuse, intake, review]:
    save_evidence(p)
for n,x in deps.items():
    assert sha(x['source']) == x['source_sha256'] and sha(x['object']) == x['object_sha256'], n
    for e in x.get('verified_evidence', []):
        if e['kind'] == 'frozen_accepted_returning_closure':
            assert fm[n]['source_sha256'] == x['source_sha256'] and fm[n]['olean_sha256'] == x['object_sha256'], n
            continue
        assert sha(e['path']) == e['sha256']
        r = json.loads(Path(e['path']).read_text())
        save_evidence(e['path'])
        assert r['source_sha256'] == x['source_sha256'] and r.get('olean_sha256',r.get('object_sha256')) == x['object_sha256'], n
        if e['kind'] == 'complete_local_receipt':
            assert r['passed'] and r['axiom_audit_passed'] and r['source_unchanged']
            assert {s['name']:s['exit_code'] for s in r['steps']} == {'compile':0,'official_kernel_replay':0}
            for s in r['steps']:
                assert sha(s['log']) == s['log_sha256']
                save_evidence(s['log'])
        else:
            assert r['state'] == 'STRICT_COMPILE_OFFICIAL_REPLAY_AXIOM_AUDIT_PASS'
            assert r['compile_exit'] == r['replay_exit'] == 0 and r['source_unchanged'] and r['object_unchanged']

for x in rd['checked_project_closure']:
    n = x['module']
    if n in deps:
        assert deps[n]['source_sha256'] == x['source_sha256'] and deps[n]['object_sha256'] == x['object_sha256']
        continue
    c = ci['modules'][n]
    assert c['status'] == 'EXACT_ACCEPTED_CI_REUSE_IN_SEPARATE_OVERLAY'
    assert c['source_sha256'] == x['source_sha256'] and c['object_sha256'] == x['object_sha256']
    deps[n] = {'module':n, 'source':x['source_path'], 'source_sha256':x['source_sha256'], 'object':x['object_path'], 'object_sha256':x['object_sha256'], 'imports':c['imports'], 'verified_evidence':[{'kind':'exact_accepted_ci_intake','path':str(intake),'sha256':sha(intake),'original_acceptance':c['canonical_acceptance']}]}

a = W/'provenance/root_eight_closing_fifth_accepted_a885fe14'
r = json.loads((a/'receipt.json').read_text())
assert sha(a/'receipt.json') == '9800b3c9be6024e132f8df5478443e5aaeeaf4d3a536be2b393b79692590b35a'
assert r['passed'] and r['source_unchanged'] and r['axiom_audit_passed']
assert {s['name']:s['exit_code'] for s in r['steps']} == {'compile':0,'official_kernel_replay':0}
for p in [a/'receipt.json',a/'compile.log',a/'official_kernel_replay.log',a/'manifest.json']:
    save_evidence(p)
for s in r['steps']:
    assert sha(a/(s['name']+'.log')) == s['log_sha256']
n = r['module']
deps[n] = {'module':n,'source':str(a/'source.lean'),'source_sha256':r['source_sha256'],'object':str(a/'target.olean'),'object_sha256':r['olean_sha256'],'imports':imports(a/'source.lean'),'verified_evidence':[{'kind':'complete_local_receipt','path':str(a/'receipt.json'),'sha256':sha(a/'receipt.json')}]}
assert len(deps) == 145

records = {}
for n,x in deps.items():
    q = root/(n.replace('.','/')+'.lean')
    q.parent.mkdir(parents=True, exist_ok=True)
    for key,suffix in [('source','.lean'),('object','.olean')]:
        p = Path(x[key])
        assert sha(p) == x[key+'_sha256'], n
        t = q.with_suffix(suffix)
        t.write_bytes(p.read_bytes())
        assert sha(t) == x[key+'_sha256']
        t.chmod(0o444)
    assert imports(q) == x['imports'], (n,imports(q),x['imports'])
    assert all(i in deps for i in imports(q)), n
    records[n] = {**x,'frozen_source':str(q),'frozen_object':str(q.with_suffix('.olean'))}

targets = {}
for name,h in [('Phase226NinePrefix','181af7e68f8730da06a0f2ae32c3b5f2103064b42041ef928118cf9ae7cdef11'),('RootEightClosingFifthRefined','e0f944ed88358b8d1bea858b1674a68ce671e593557d97a476c9b079c9414c64')]:
    n = 'P196.UniformCapLeftTailDynamics.'+name
    p = W/'provenance/root_eight_closing_fifth_refinement_candidate'/(name+'.lean')
    assert sha(p) == h
    q = root/(n.replace('.','/')+'.lean')
    q.parent.mkdir(parents=True, exist_ok=True)
    q.write_bytes(p.read_bytes())
    targets[n] = {'source':str(q),'source_sha256':h,'original_source':str(p)}
for n,x in targets.items():
    assert all(i in records or i in targets for i in imports(x['source'])), n
assert records['P196.N76WidthFourExclusion.WidthFourFrames']['source_sha256'] == '99940b2a6cf8f2b5749e566831636d5972abd2850480583ab5f40466d73f7911'
runner = W/'lean_work/build.py'
assert sha(runner) == '28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00'
(root/'build.py').write_bytes(runner.read_bytes())
pre = {'status':'READY_TWO_NEW_TARGETS_ONLY','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'root':str(root),'dependency_count':len(records),'dependencies':records,'targets':targets,'evidence':evidence,'source_preflight':{'path':str(origin),'sha256':sha(origin)},'runner_sha256':sha(runner),'review_sha256':sha(review),'established_inputs_rebuilt':0,'established_inputs_replayed':0,'frame_environment':'AUTHOR_99940','preparation_script_sha256':sha(__file__),'limits':{'address_space_bytes':8*1024**3,'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'cpu_slot':11}}
p = root/'preflight.json'
p.write_text(json.dumps(pre,indent=2)+'\n')
with p.open('rb') as f:
    os.fsync(f.fileno())
pointer = B/'closing_refinement_gate_pointer.json'
tmp = pointer.with_suffix('.tmp')
tmp.write_text(json.dumps({'root':str(root),'preflight':str(p),'preflight_sha256':sha(p),'status':'READY'},indent=2)+'\n')
os.replace(tmp,pointer)
print(json.dumps({'root':str(root),'preflight_sha256':sha(p),'dependencies':145,'targets':list(targets),'copied_bytes':sum(x.stat().st_size for x in root.rglob('*') if x.is_file())}))
