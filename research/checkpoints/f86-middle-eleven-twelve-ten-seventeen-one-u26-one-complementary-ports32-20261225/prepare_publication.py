from pathlib import Path
import ast,gzip,json,hashlib,shutil,re
P=Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[('seven_ports','ComplementaryNineSevenPorts','audit-complementary-nine-seven-ports-0001'),('seven_path32','SeventeenOneU26OneComplementarySeven32','audit-seventeen-one-u26-one-complementary-seven32-0001'),('sixteen_path32','SeventeenOneU26OneComplementarySixteen32','audit-seventeen-one-u26-one-complementary-sixteen32-0001'),('future16','ComplementaryFutureNineSixteenBound','audit-complementary-future-nine-sixteen-bound-0001'),('three_rows32','SeventeenOneU26OneComplementaryThreeRows32','audit-seventeen-one-u26-one-complementary-three-rows32-0001')]
texts=[];bins=[];receipts=[];stages=[];types={};deps={};phase=[]
for key,m,dn in items:
 d=Path('/workspace/scratch')/dn;out=P/key;out.mkdir(exist_ok=True)
 r=json.loads((d/'LEAN_VERIFICATION.json').read_text());s=(d/(m+'.lean')).read_text();a=(d/(m+'Audit.lean')).read_text()
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a)
 assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
 raw=d.joinpath(m+'.olean').read_bytes();assert fp(raw)==r['object'];z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
 carrier=key+'/'+m+'.olean.gz';P.joinpath(carrier).write_bytes(z);bins.append({'path':carrier,**fp(z),'raw':fp(raw),'kind':'checked-object-gzip'})
 for q in sorted(d.rglob('*')):
  if q.is_file() and q.suffix in ['.lean','.py','.json','.log'] and q.name!='SELECTED32_EXPLORATION.json':
   name=key+'/'+str(q.relative_to(d));dest=P/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(q,dest);texts.append(name)
 failed=[]
 for f in sorted(d.glob('failed_attempt*')):
  x=json.loads((f/'LEAN_VERIFICATION.json').read_text());assert x['status']=='FAILED' and len(x['stages'])==1
  failed.append({'path':key+'/'+f.name,'source':fp((f/(m+'.lean')).read_bytes()),'audit':fp((f/(m+'Audit.lean')).read_bytes()),'stages':x['stages']})
  stages.extend(dict(t,component=key,attempt=f.name,kind='failed_full_compile') for t in x['stages'])
 for f in sorted(d.glob('diagnostic_*')):
  if (f/'DIAGNOSTIC_RECEIPT.json').exists():
   x=json.loads((f/'DIAGNOSTIC_RECEIPT.json').read_text());assert x['no_object_requested'] and x['dependency_objects_unchanged']
   stages.append(dict(x,component=key,attempt=f.name,kind='private_prefix_diagnostic'))
 stages.extend(dict(t,component=key,attempt='successful',kind='checked_current_stage') for t in r['stages'])
 receipts.append({'component':key,'module':m,'source':{'path':key+'/'+m+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+m+'Audit.lean',**fp(a)},'new_object':r['object'],'carrier':carrier,'axioms':r['axioms'],'limits':r['limits'],'stages':r['stages'],'failed_attempts':failed,'full_original_consumer_compiled':False})
 types[key]={v.group(1):s[v.start():s.index(' := by',v.start())] for v in re.finditer(r'^theorem (\w+)',s,re.M)}
 dd={}
 for node in ast.parse((d/'verify_three_stages.py').read_text()).body:
  if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id=='dependency_objects':dd=ast.literal_eval(node.value)
 assert all(fp(Path(k).read_bytes())['sha256']==v for k,v in dd.items());deps[key]=dd
 phase.append({'component':key,'preserved_preparation':key+'/SOURCE_SCOPE.json','current_status':r['status'],'qualification':'The component-local UNCOMPILED status describes the retained pre-execution phase only. Current successful stage receipts are operative evidence of these isolated components.'})
e=Path('/workspace/scratch/audit-complementary-nine-seven-ports-0001/SELECTED32_EXPLORATION.json').read_bytes();z=gzip.compress(e,compresslevel=9,mtime=0);assert gzip.decompress(z)==e
ep='seven_ports/SELECTED32_EXPLORATION.json.gz';P.joinpath(ep).write_bytes(z);bins.append({'path':ep,**fp(z),'raw':fp(e),'kind':'exploratory-json-gzip'})
ref=Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001');rr=json.loads((ref/'LEAN_VERIFICATION.json').read_text())
assert rr['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and fp((ref/'NineMatchedAncestorPorts.olean').read_bytes())==rr['object']
for n in ['NineMatchedAncestorPorts.lean','NineMatchedAncestorPortsAudit.lean','LEAN_VERIFICATION.json','PUBLICATION.json']:
 dest=P/'reference'/n;dest.parent.mkdir(exist_ok=True);shutil.copy2(ref/n,dest);texts.append('reference/'+n)
save('CHECKED_ANCESTOR_API_REUSE.json',{'schema':1,'author':'uniform_gluing','publication':json.loads((ref/'PUBLICATION.json').read_text()),'source':rr['source'],'audit':rr['audit'],'object':rr['object'],'used_apis':['same_matched_ancestor_transfer','same_two_phase_ancestor_ports'],'unused_standard_frame_api':'same_seven_phase_ancestor_ports','historical_stages_repeated':0,'fresh_independent_review_claim':False})
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'FIVE_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT_PASS','components':receipts,'successful_current_stage_repetitions':0,'original_acquisitions':0,'global_native_gate_invocations':0})
save('PUBLIC_TYPES.json',{'schema':1,'complete_public_headers':types,'literal_audits':'All current imported audits retain complete telescopes; every named row list used in an actual public conclusion is expanded literally in its audit.'})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'successful_current_stages':sum(x['kind']=='checked_current_stage' for x in stages),'failed_full_compile_processes':sum(x['kind']=='failed_full_compile' for x in stages),'private_prefix_diagnostics':sum(x['kind']=='private_prefix_diagnostic' for x in stages),'stages':stages,'total_seconds':sum(x['seconds'] for x in stages),'successful_current_stage_repetitions':0,'historical_imported_stages_repeated':0,'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_local_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_objects_pinned_pre_post_current_stages':True,'prior_complementary_component':{'commit':'4cf1e3b87c67799296ea9a8a637039921e2d8a66','readback':'2d52be14e174677697c642719c1461b96b79b17c'},'general_checked_ancestor_api':'CHECKED_ANCESTOR_API_REUSE.json'})
save('SCOPE_PHASE_HISTORY.json',{'schema':1,'components':phase,'failed_attempt_qualification':'All failed compiles, including any empty-log timeout, remain complete. An empty log supplies no within-tactic hotspot. Every source correction has a full inverse, with unchanged public types and literal audits. The missing second reflected-zero obstruction was an unproved private row-filter gap and was supplied from the actual equations.'})
scope={'schema':1,'status':'CHECKED_ACTUAL_COMPLEMENTARY_NINE_PORTS_AND_THREE_ROW_RESTRICTION','common_selected_guard':['U26=1','U27=9','U28=12','U29=9','U31=9'],'same_history':'Every actual composition retains the exact existing SAME A/P/U and Q/B/C/D telescope.','generic_finite_width':'A0=9, growth of A and the matched low/reflected carry force the next position to be strictly interior. No endpoint is silently treated as interior.','P31_seven':'P32=2 and matched A32 base2, with V>=34,L>=36. If U33=9, then P33=7/A33 base5 and P34=11/A34 base6; V>=36,L>=38 and complementary future polarity persists.','P31_sixteen_three_rows32':[[9,6,14,8,18,1,0,1],[9,6,14,9,9,1,1,0],[11,9,9,9,9,0,1,0]],'row_order':['P32','U32','T32','R32','Q32','reflectedU33','reflectedT33','reflectedR33'],'exact_removed_future_row':[9,6,13,7,16,0,1,1],'removal_reason':'The actual future nine/sixteen pair forces Q33<=11, while its incoming U/T/R equations force Q33>=14.','unconditional_nine_propagation':False,'whole_branch_exclusion':False,'realizability_claim':False,'full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','global_admission':False,'P196':'UNDECIDED'}
save('SOURCE_SCOPE.json',scope)
P.joinpath('README.md').write_text('''# Checked complementary-nine ancestor ports and column32 restrictions

The generic carry lemma proves the finite-width increase directly: with A0=9, growth and a matched low/reflected carry, the next index cannot be the last A column. The general complementary P7 step preserves the low101/reflected010 triple-nine state, and its matched-base0 specialization forces P_next=2 and matched A_next base2. The generic ancestor APIs are reused from the unchanged checked Uniform component; its standard RunFrame theorem is not transferred.

The actual U26=1,U27=9,U28=12,U29=9,U31=9 history has two P31 alternatives. P31=7 enters P32=2/base2. If U33=9, the same actual ancestry then passes through P33=7/base5 and P34=11/base6, with explicit width increases and future polarity preservation. This remains conditional on the indicated nine value.

For P31=16, the exact next equations first leave four correlated rows32. The actual future lemma for q_i=9,q_next=16 and the corresponding B state proves q_nextnext<=11. Applied to the remaining Q32=16 candidate, the actual incoming recurrence gives Q33>=14, excluding that candidate. Three full correlated rows remain; they are displayed in SOURCE_SCOPE and expanded literally in the imported audit.

All five isolated components have successful compile, official replay and literal imported audit stages under60 CPU/60 wall seconds, one CPU,8GiB address space and64MiB stack. Every failed attempt and exact source repair is retained. No successful stage, old imported stage, original acquisition, compact decoder or global native gate was repeated. These are conditional necessary consequences, with no realizability, full-branch closure or P196 decision claimed. The full original consumer is unchanged.
''')
texts+=['prepare_publication.py','CHECKED_ANCESTOR_API_REUSE.json','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SCOPE_PHASE_HISTORY.json','SOURCE_SCOPE.json','README.md']
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in texts],'binary_files':[{k:v for k,v in x.items() if k not in ['raw','kind']} for x in bins],'self_omitted':True});texts.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',texts)
print(json.dumps({'texts':len(texts),'text_bytes':sum(P.joinpath(n).stat().st_size for n in texts),'binaries':len(bins),'processes':len(stages),'seconds':sum(x['seconds'] for x in stages)}))
