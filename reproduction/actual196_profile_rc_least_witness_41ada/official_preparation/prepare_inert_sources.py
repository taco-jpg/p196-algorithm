#!/usr/bin/env python3
"""Write inert exact source derivatives for the first ProfileRcLeastWitness replay."""
from pathlib import Path
import ast, hashlib, json
R=Path('/workspace/scratch/41adaf5a294f')
D=R/'profile_rc_least_witness'
P=D/'prepared_packet_90eaa'
G=D/'official_gate'
REV=R/'collector_reverse_correspondence/official_gate'
CUT=R/'reachable_cutoff_lower_bound/official_gate'
sha=lambda b:hashlib.sha256(b).hexdigest()
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(b)
def dump(p,x):put(p,(json.dumps(x,indent=2)+'\n').encode())
def change(text,edits,before,after,n=1,label=''):
    assert text.count(before)==n,(label,before,text.count(before),n)
    start=0
    for _ in range(n):
        at=text.index(before,start)
        edits.append({'label':label,'offset':at,'before':before,'after':after})
        text=text[:at]+after+text[at+len(before):]
        start=at+len(after)
    return text
def many(text,edits,before,after,label=''):
    return change(text,edits,before,after,text.count(before),label)
def verify(original,result,edits):
    v=original
    for e in edits:
        o=e['offset'];assert v[o:o+len(e['before'])]==e['before']
        v=v[:o]+e['after']+v[o+len(e['before']):]
    assert v==result
    for e in reversed(edits):
        o=e['offset'];assert v[o:o+len(e['after'])]==e['after']
        v=v[:o]+e['before']+v[o+len(e['after']):]
    assert v==original
def scope(text):
    a=text.index('def source_scope(plan):')
    b=text.index('def protected(plan):',a)
    return text[a:b]
assert not G.exists()
oldw=(REV/'run_first_replay.py').read_text()
oldf=(REV/'freeze_actual_plan.py').read_text()
oldscope=scope((CUT/'run_first_replay.py').read_text())
assert sha(oldw.encode())=='07517a53fae8e8e8cc2d69b5c9d7c74f5290d558fac68364d836db30dc0a2807'
assert sha(oldf.encode())=='6da23f63d5bf5e63455d6d87e880fd0f4a172f3507a176fd0d8fa4167e0fa109'
helper=(REV/'replay_owned_module.py').read_bytes()
assert sha(helper)=='6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
ns='Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness'
source='91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01'
obj='76385503c9ba6c86179c1f52acb352ae18d8e4dcba723d5e919ad1c6b76c9117'
splan='5d8afe61bd412d41bf593b9f5e69385b62458fb53046d247292ac4b4fc8cf97a'
inventory='f2f76573c59a7a4a8add7a424b7197df2b9fa373946a44af6bdc1826152e80c0'
harness='7b9b7faae0ceda9f6a20ee457a993e5f2c0a3e7e11994bc1223a32802b82b5da'
se=[];s=oldscope
for before,after in [
 ('Agent104.DFASafety.AnchoredReachableOrder.ReachableCutoffLowerBound',ns),
 ('ReachableCutoffLowerBound','ProfileRcLeastWitness'),
 ('ec4bbf51faf452d89b280764c157d4365ad87ee7','90eaa8963758490b92819069974f0bab7a39214a'),
 ('reproduction/actual196_reachable_cutoff_lower_bound_41ada/source_packet','reproduction/actual196_profile_rc_least_witness_41ada/source_packet'),
 ('b65c2d3b3309a0a890d3f4e121f8ce543a06aabb9ea4c76709d7b67b6b4292b5',splan),
 ('b8d088a4432b2a9546e399faad7b4dd3e0fbd21c68ed6f2989ca0f9c2ba5be54',source)]:
 s=many(s,se,before,after,'Exact Rc scope metadata')
verify(oldscope,s,se)
we=[];w=change(oldw,we,scope(oldw),s,label='Accepted78 scope with exact Rc metadata')
for before,after in [
 ("D = ROOT / 'collector_reverse_correspondence'","D = ROOT / 'profile_rc_least_witness'"),
 ("PLAN_SHA = '874131bb1c7a5c714cbd9810fb96f32afa987630a94cc46ae01a2289eab6939d'","PLAN_SHA = '__ACTUAL_PLAN_SHA__'"),
 ("SOURCE_PLAN_SHA = '81c1de40925e174bec453734931a29e799929ce6bc37236291a31d41ce28a91b'","SOURCE_PLAN_SHA = '"+splan+"'"),
 ("INVENTORY_SHA = '57853e8a89fc4650dcb98aa0964d8f894b9002a0a3f035b3279521e4afdf7ddc'","INVENTORY_SHA = '"+inventory+"'"),
 ("COMPILE_HARNESS_SHA = '40c3ce886873e6c8f20cc7c209d7a1a6becd2e1c4bcb30a5887ebf66e1ab7cb5'","COMPILE_HARNESS_SHA = '"+harness+"'"),
 ("plan['endpoint_count'] == 4","plan['endpoint_count'] == 8"),
 ('PASS_PROFILE_COLLECTOR_REVERSE_FIRST_REPLAY_SOURCE_REVIEW','PASS_PROFILE_RC_LEAST_WITNESS_FIRST_REPLAY_SOURCE_REVIEW'),
 ('p196-profile-collector-reverse-first-replay-invocation-v1','p196-profile-rc-least-witness-first-replay-invocation-v1'),
 ("'AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse'","'AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness'")]:
 w=change(w,we,before,after,label='Sole new Rc first-replay binding')
w=many(w,we,'ProfileCollectorReverse','ProfileRcLeastWitness','Sole target name')
verify(oldw,w,we);ast.parse(w)
oldfunc={n.name:ast.dump(n,include_attributes=False)for n in ast.parse(oldw).body if isinstance(n,ast.FunctionDef)}
newfunc={n.name:ast.dump(n,include_attributes=False)for n in ast.parse(w).body if isinstance(n,ast.FunctionDef)}
unchanged=['need','sha','write','_audit','protected']
assert all(oldfunc[n]==newfunc[n]for n in unchanged)
fe=[];f=oldf
for before,after in [
 ('ProfileCollectorReverse','ProfileRcLeastWitness'),
 ('Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse',ns),
 ("D = ROOT / 'collector_reverse_correspondence'","D = ROOT / 'profile_rc_least_witness'\nREVERSE = ROOT / 'collector_reverse_correspondence'"),
 ("SOURCE = '1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c'","SOURCE = '"+source+"'"),
 ("OBJECT = '053a8804cab5cf9a8d3e3ecc11ead5ebb68b18f62778979a02f77dbc4cff3137'","OBJECT = '"+obj+"'"),
 ('OBJECT_BYTES = 136856','OBJECT_BYTES = 383504'),
 ("COMP = 'c19a1c8000ce0080de8d78cc771b62b563b673b96f572417715d31a8cc6a9a0e'","COMP = '8f5fde4588be5a25968b7abe91c455d91f42dee5ba6879094ad0e4d82cbd6f9a'"),
 ("OLDWRAPPER = 'fbd0c54602a3953cb35ee8b37779661937598e1615da8f466a2801b34ba89869'","OLDWRAPPER = '07517a53fae8e8e8cc2d69b5c9d7c74f5290d558fac68364d836db30dc0a2807'"),
 ("OLD_REVIEW = '0506bc9247996dbee4dd1e3c843a4affb1686cd787644fe678683f6fcabf0a72'","OLD_REVIEW = '79fa3bb21e4fc4e554b96bb7211235b2fdd8e582b93eb4f5570280f57b5d5e9f'"),
 ("COMPILE_REVIEW = '8a40fdc73813a96012888d823fc1a36678c51f3522174b0e668725157ac1e47a'","COMPILE_REVIEW = '530f81b6f078feb18d34d1f1b164b0535d9218f933d5d123f70cb0d108fbef07'"),
 ("SPLAN = '81c1de40925e174bec453734931a29e799929ce6bc37236291a31d41ce28a91b'","SPLAN = '"+splan+"'"),
 ("INV = '57853e8a89fc4650dcb98aa0964d8f894b9002a0a3f035b3279521e4afdf7ddc'","INV = '"+inventory+"'"),
 ("HARNESS = '40c3ce886873e6c8f20cc7c209d7a1a6becd2e1c4bcb30a5887ebf66e1ab7cb5'","HARNESS = '"+harness+"'"),
 ("TEMPLATE = 'c0be251a3eec8218c27468df70e71bf77b6d09eecfef6c5fa66bff9a3b838c18'","TEMPLATE = '"+sha(w.encode())+"'"),
 ("SCOPE = '66803a70390b21d2c82c0a8d23bb709a0b861aeb621476cc69b4c5accb7fc538'","SCOPE = '"+sha(s.encode())+"'"),
 ("COMMIT = 'c14a9bd56cf644725d5e1111128a1954805b9fd9'","COMMIT = '90eaa8963758490b92819069974f0bab7a39214a'"),
 ("SUBDIR = 'reproduction/actual196_reverse_collector_correspondence_41ada/source_packet'","SUBDIR = 'reproduction/actual196_profile_rc_least_witness_41ada/source_packet'"),
 ("PUBLISHED_PLAN = 'eb22d8ea03ec80f6da54084b1770aba20a03451a33735d5ec18f3861d375b053'","PUBLISHED_PLAN = '"+splan+"'\nREVERSE_REPORT = '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b'\nSOURCE_REVIEW = 'ad5b0a843939fc925e5ab96dfdd2cb9dfa9dae95552d8a7a2b3fa6312fef6faa'"),
 ("PROFILE / 'official_gate/run_first_replay.py'","REVERSE / 'official_gate/run_first_replay.py'"),
 ("PROFILE / 'official_gate/independent_replay_review.json'","REVERSE / 'official_gate/independent_replay_review.json'"),
 ("PROFILE / 'official_gate/replay_owned_module.py'","REVERSE / 'official_gate/replay_owned_module.py'"),
 ("D / 'harness/root_compile_boundary_review.json'","D / 'first_compile_operations_review.json'"),
 ("D / 'harness/evidence/semantic_source_review.json'","D / 'source_api_review.json'"),
 ("D / 'harness/freeze_receipt.json'","D / 'first_compile_installation.json'"),
 ("D / 'harness/source_derivation.json'","D / 'prepared_packet_90eaa/compile_preparation/derivation.json'"),
 ("G / 'history/accepted_profile_witness_wrapper.py.txt'","G / 'history/accepted_reverse_wrapper.py.txt'"),
 ('Controller must exactly invert to accepted ProfileWitness source','Controller must exactly invert to accepted Reverse source')]:
 f=many(f,fe,before,after,'Exact actual source/compile/provenance binding')
f=change(f,fe,"(D / 'source_packet/endpoint_plan.json', PUBLISHED_PLAN)]:","(D / 'source_packet/endpoint_plan.json', PUBLISHED_PLAN),\n                      (REVERSE / 'verification.json', REVERSE_REPORT),\n                      (D / 'source_api_review.json', SOURCE_REVIEW)]:",label='Actual accepted Reverse and new source review')
f=change(f,fe,"profile = load(PROFILE / 'verification.json')","profile = load(PROFILE / 'verification.json')\n    reverse = load(REVERSE / 'verification.json')",label='Separate accepted Reverse report')
f=change(f,fe,"(profile, 1, 9)]:","(profile, 1, 9), (reverse, 1, 4)]:",label='Actual Reverse1/4 evidence')
f=change(f,fe,"need(len(allowed) == 77, 'Exactly77 accepted imports before the new reverse theorem')","need(len(allowed) == 77 and allowed == reverse['accepted_module_pins'], 'Exact accepted77 preserved by Reverse')\n    for record in reverse['modules']:\n        need(record['module'] not in allowed, 'Reverse target is a separate accepted input')\n        allowed[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}\n    need(len(allowed) == 78, 'Exactly78 accepted imports before the new Rc theorem')",label='One actual accepted Reverse import')
for before,after in [
 ("inventory['prospective_total_module_closure'] == 78 and inventory['accepted_dependency_modules'] == 77","inventory['prospective_total_module_closure'] == 79 and inventory['accepted_dependency_modules'] == 78"),
 ("inventory['accepted_dependency_compiles'] == inventory['accepted_dependency_replays']","inventory['old_import_compiles'] == inventory['old_import_replays']"),
 ("spec['source']['bytes'] == 6250","spec['source']['bytes'] == 14410"),
 ("spec['endpoint_count'] == 4","spec['endpoint_count'] == 8"),
 ("len(spec['endpoints']) == len(set(spec['endpoints'])) == 4","len(spec['endpoints']) == len(set(spec['endpoints'])) == 8"),
 ("len(inventory['modules']) == 77","len(inventory['modules']) == 78"),
 ("len(closure) == 78","len(closure) == 79"),
 ("for path, value in profile['protected_inputs'].items():","for path, value in reverse['protected_inputs'].items():"),
 ("accepted_dir = PROFILE / 'accepted_result'","accepted_dir = REVERSE / 'accepted_result'"),
 ("'endpoint_count': 4","'endpoint_count': 8"),
 ("'accepted_import_module_count': 77","'accepted_import_module_count': 78"),
 ("'modules': 1, 'endpoints': 4, 'accepted_imports': 77, 'closure_modules': 78","'modules': 1, 'endpoints': 8, 'accepted_imports': 78, 'closure_modules': 79"),
 ("p196-profile-collector-reverse-first-official-plan-v1","p196-profile-rc-least-witness-first-official-plan-v1"),
 ("p196-profile-collector-reverse-plan-freeze-v1","p196-profile-rc-least-witness-plan-freeze-v1"),
 ("'new_reverse_collector_clause_correspondence': True,","'new_reverse_collector_clause_correspondence': False,\n            'prior_reverse_verification_sha256': REVERSE_REPORT,\n            'compiled_only_result_commit': 'b98ecd24c66282a1a695067c65c89c3e62c44ecc',\n            'new_profile_rc_least_witness': True, 'chosen_witness_only': True,")]:
 f=change(f,fe,before,after,label='Exact Rc scope and inherited acceptance')
f=change(f,fe,"    for path, value in reverse['protected_inputs'].items():","    for path, value in cr['protected_inputs_before'].items():\n        keep(Path(path), value)\n    for path, value in reverse['protected_inputs'].items():",label='Preserve every actual compile-time protected input')
f=change(f,fe,"for path in [PROFILE / 'verification.json',","for path in [REVERSE / 'verification.json', PROFILE / 'verification.json',",label='Retain actual accepted Reverse primary')
f=change(f,fe,"D / 'source_packet', D / 'harness/history']","D / 'source_packet', D / 'harness/history', D / 'prepared_packet_90eaa']",label='Retain original exact preparation packet')
verify(oldf,f,fe);ast.parse(f)
assert 'subprocess' not in f and 'importlib' not in f
# Only materialize exact owned metadata; no imported Lean source/object is copied.
for path in sorted((P/'source_packet').rglob('*')):
    if path.is_file():put(D/'source_packet'/path.relative_to(P/'source_packet'),path.read_bytes())
for name in ['endpoint_plan.json','import_inventory.json']:
    put(D/'harness'/name,(P/'source_packet'/name).read_bytes())
review_files=[p for p in P.rglob('*.json')if sha(p.read_bytes())=='ad5b0a843939fc925e5ab96dfdd2cb9dfa9dae95552d8a7a2b3fa6312fef6faa']
assert len(review_files)==1
put(D/'source_api_review.json',review_files[0].read_bytes())
put(G/'history/accepted_reverse_wrapper.py.txt',oldw.encode())
put(G/'history/accepted_reverse_freezer.py.txt',oldf.encode())
put(G/'history/accepted78_source_scope.py.inc',oldscope.encode())
put(G/'source_scope.py.inc',s.encode())
put(G/'run_first_replay.py.template',w.encode())
put(G/'replay_owned_module.py',helper)
put(G/'freeze_actual_plan.py',f.encode())
dump(G/'wrapper_derivation.json',{'schema':'p196-profile-rc-least-wrapper-exact-derivation-v1','original_wrapper_sha256':sha(oldw.encode()),'template_sha256':sha(w.encode()),'helper_sha256':sha(helper),'edits':we,'inverse':'EXACT','unchanged_functions':unchanged})
dump(G/'scope_derivation.json',{'schema':'p196-profile-rc-least-source-scope-derivation-v1','original_sha256':sha(oldscope.encode()),'sha256':sha(s.encode()),'edits':se,'inverse':'EXACT','accepted_dependency_modules':78,'scope_source_only':True})
dump(G/'freezer_derivation.json',{'schema':'p196-profile-rc-least-freezer-exact-derivation-v1','original_sha256':sha(oldf.encode()),'sha256':sha(f.encode()),'edits':fe,'inverse':'EXACT','actual_compile_receipt_sha256':'8f5fde4588be5a25968b7abe91c455d91f42dee5ba6879094ad0e4d82cbd6f9a','object_sha256':obj,'old_import_replays':0,'freezer_invocations':0})
rows=[]
for p in sorted(G.rglob('*')):
    if p.is_file():rows.append({'path':str(p.relative_to(G)),'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size})
dump(G/'source_preparation.json',{'schema':'p196-profile-rc-least-first-official-source-preparation-v1','status':'INERT_PENDING_FREEZER_AND_TEMPLATE_INDEPENDENT_REVIEW','source_commit':'90eaa8963758490b92819069974f0bab7a39214a','compiled_only_commit':'b98ecd24c66282a1a695067c65c89c3e62c44ecc','source_sha256':source,'object_sha256':obj,'object_bytes':383504,'module_count':1,'endpoint_count':8,'accepted_import_modules':78,'closure_modules':79,'files':rows,'freezer_invocations':0,'compiler_calls':0,'checker_calls':0,'controls':0,'old_proof_replays':0})
print(json.dumps({'freezer_sha256':sha(f.encode()),'template_sha256':sha(w.encode()),'scope_sha256':sha(s.encode()),'freezer_edits':len(fe),'wrapper_edits':len(we),'scope_edits':len(se),'files':len(rows),'new_proof_calls':0}))

