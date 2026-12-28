from pathlib import Path
import ast,gzip,json,hashlib,shutil,re
P=Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[('future_9_18_9','ComplementaryFutureNineEighteenNine','audit-complementary-future-nine-eighteen-nine-0001'),('exclude_18_9','SeventeenOneU26OneEighteen32Nine33Exclusion','audit-seventeen-one-u26-one-eighteen32-nine33-exclusion-0001'),('convergence34','SeventeenOneU26OneComplementaryConvergence34','audit-seventeen-one-u26-one-complementary-convergence34-0001')]
texts=[];bins=[];receipts=[];stages=[];types={};deps={}
for key,m,dn in items:
 d=Path('/workspace/scratch')/dn;(P/key).mkdir(exist_ok=True)
 r=json.loads((d/'LEAN_VERIFICATION.json').read_text());s=(d/(m+'.lean')).read_text();a=(d/(m+'Audit.lean')).read_text()
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a)
 assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
 raw=(d/(m+'.olean')).read_bytes();assert fp(raw)==r['object'];z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
 carrier=key+'/'+m+'.olean.gz';(P/carrier).write_bytes(z);bins.append({'path':carrier,**fp(z),'raw':fp(raw)})
 for q in sorted(d.rglob('*')):
  if q.is_file() and q.suffix in ['.lean','.py','.json','.log']:
   n=key+'/'+str(q.relative_to(d));dest=P/n;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(q,dest);texts.append(n)
 failed=[]
 for f in sorted(d.glob('failed_attempt*')):
  j=json.loads((f/'LEAN_VERIFICATION.json').read_text());assert j['status']=='FAILED' and len(j['stages'])==1
  failed.append({'directory':key+'/'+f.name,'source':fp((f/(m+'.lean')).read_bytes()),'audit':fp((f/(m+'Audit.lean')).read_bytes()),'stages':j['stages']})
  stages.extend(dict(t,component=key,attempt=f.name,kind='failed_full_compile') for t in j['stages'])
 stages.extend(dict(t,component=key,attempt='successful',kind='checked_current_stage') for t in r['stages'])
 receipts.append({'component':key,'module':m,'source':{'path':key+'/'+m+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+m+'Audit.lean',**fp(a)},'new_object':r['object'],'carrier':carrier,'axioms':r['axioms'],'limits':r['limits'],'stages':r['stages'],'failed_attempts':failed,'full_original_consumer_compiled':False})
 types[key]=json.loads((d/'PUBLIC_TYPES.json').read_text());dd={}
 for n in ast.parse((d/'verify_three_stages.py').read_text()).body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':dd=ast.literal_eval(n.value)
 assert all(fp(Path(k).read_bytes())['sha256']==v for k,v in dd.items());deps[key]=dd
scope={'schema':1,'status':'CHECKED_ACTUAL_SUBCASE_EXCLUSION_AND_CONDITIONAL_CONVERGENCE','generic_future':'Actual growing q and actual small two-row future: q_i=9,q_i+1=18,q_i+2=9, lowq_i=1,B_i=0,lowB_i=0 force q_i+3=18.','actual_exclusion':'Under the unchanged SAME history with U26=1,U27=9,U28=12,U29=9,U31=9,P31=16,Q32=18, U33 cannot equal9. The actual future forces Q34=18 whereas the incoming dual frame excludes18.','actual_convergence':'Under the same history and U31=U32=U33=9, both P31 alternatives converge at SAME P33=7,A33=5+9backA33,lowA34=backA33, then P34=11,A34=6+9backA34,lowA35=backA34. V>=36,L>=38 and U/T/R/Q34 are all9 with complementary low101/reflected010 and preserved actual future polarity.','conditional_nine_guards':['U31=9','U32=9','U33=9'],'unconditional_nine_propagation':False,'whole_U26_one_branch_exclusion':False,'realizability_claim':False,'full_original_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','global_admission':False,'P196':'UNDECIDED'}
save('SOURCE_SCOPE.json',scope)
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'THREE_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT_PASS','components':receipts,'successful_stage_repetitions':0,'historical_stage_repetitions':0,'original_acquisitions':0,'global_native_gate_invocations':0})
save('PUBLIC_TYPES.json',{'schema':1,'complete_component_public_types':types,'same_history_preserved':True,'literal_audit_complete':True})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'successful_current_stages':sum(s['kind']=='checked_current_stage' for s in stages),'failed_full_compile_processes':sum(s['kind']=='failed_full_compile' for s in stages),'stages':stages,'total_seconds':sum(s['seconds'] for s in stages),'successful_current_stage_repetitions':0,'historical_imported_stages_repeated':0,'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_local_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_objects_pinned_pre_and_post':True,'current_ports32':{'commit':'d66f8d4235759e2cc26c81ce31e27aef351e6931','readback':'a093126950c0e8f8313ad17cfacdb8e16fb14df4'},'generic_parent_api_repeated':False})
save('SCOPE_PHASE_HISTORY.json',{'schema':1,'preparation_labels':'The component-local UNCOMPILED_PREPARATION descriptions are exact retained historical states; current actual three-stage receipts establish the isolated results.','failed_compile':'The first generic future compile failed on unavailable Nat.reduceLe/Nat.reduceEq names and left sorryAx in failed diagnostic output. No failed output/object was admitted. One exact private-body line correction used available numeric reductions and omega; public type and audit unchanged.','current_scope':'The P31 alternatives are joined only under the explicit consecutive-nine guards. No generic unconditional propagation or full-original consumer compilation is claimed.'})
P.joinpath('README.md').write_text('''# Checked actual subcase exclusion and conditional ancestor convergence

The generic future theorem retains the actual growing q, its two nongrowing future rows and the digit-small third future row. A9/18/9 q pattern with the stated low and B carries forces the next q digit to18. Its actual-history application excludes the Q32=18,U33=9 subcase: the incoming low010/reflected101 equations make Q34=18 impossible.

The second actual component joins the two surviving P31 histories. Under U31=U32=U33=9, both reach the same P33=7 and matched A33 base5, then P34=11 and matched A34 base6. The proof preserves the actual witnesses, derives the extra width, and transfers the same complementary future polarity. This convergence remains conditional on the consecutive-nine guards; it is not an unconditional invariant.

All three isolated components passed compilation, official replay and complete imported literal audits with60 CPU/60 wall seconds, one CPU,8GiB address space and64MiB stack. The one failed generic compilation and its exact correction are retained. Successful stages and imported proof stages were not repeated. The full original consumer is unchanged and P196 remains undecided.
''')
texts+=['prepare_publication.py','SOURCE_SCOPE.json','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SCOPE_PHASE_HISTORY.json','README.md']
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp((P/n).read_bytes())} for n in texts],'binary_files':[{k:v for k,v in b.items() if k!='raw'} for b in bins],'self_omitted':True});texts.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',texts)
print(json.dumps({'texts':len(texts),'text_bytes':sum((P/n).stat().st_size for n in texts),'binaries':len(bins),'processes':len(stages),'seconds':sum(s['seconds'] for s in stages)}))
