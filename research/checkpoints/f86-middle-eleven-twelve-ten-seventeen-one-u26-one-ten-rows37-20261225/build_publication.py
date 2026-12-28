from pathlib import Path
import ast,gzip,hashlib,json,shutil
P=Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[('high37','SeventeenOneU26OneOne36High37','/home/agent/audit-seventeen-one-u26-one-one36-high37-0001'),('future_six_nine','OneSixNineFutureExclusion','/home/agent/audit-one-six-nine-future-exclusion-0001'),('actual_ten37','SeventeenOneU26OneTenRows37','/home/agent/audit-seventeen-one-u26-one-tenrows37-0001')]
texts=[];bins=[];receipts=[];stages=[];types={};deps={}
for key,module,dn in items:
 d=Path(dn);(P/key).mkdir(exist_ok=True);r=json.loads((d/'LEAN_VERIFICATION.json').read_text())
 s=(d/(module+'.lean')).read_bytes();a=(d/(module+'Audit.lean')).read_bytes();raw=(d/(module+'.olean')).read_bytes()
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a) and r['object']==fp(raw)
 assert r['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
 assert len(r['stages'])==3
 for t in r['stages']:
  assert t['returncode']==0 and not t['timed_out'] and t['dependency_objects_unchanged'] and t['object']==r['object']
  assert fp((d/t['log']).read_bytes())['sha256']==t['log_sha256']
 z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
 carrier=key+'/'+module+'.olean.gz';(P/carrier).write_bytes(z);bins.append({'path':carrier,**fp(z),'raw':fp(raw)})
 for q in sorted(d.rglob('*')):
  if q.is_file() and q.suffix in ['.lean','.py','.json','.log','.txt'] and q.name!='NEXT38_EXPLORATION.json':
   n=key+'/'+str(q.relative_to(d));dest=P/n;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(q,dest);texts.append(n)
 failures=[]
 for f in sorted(d.glob('failed_attempt*')):
  j=json.loads((f/'LEAN_VERIFICATION.json').read_text());assert j['status']=='FAILED' and len(j['stages'])==1 and j['stages'][0]['returncode']==1
  assert fp((f/j['stages'][0]['log']).read_bytes())['sha256']==j['stages'][0]['log_sha256']
  failures.append({'directory':key+'/'+f.name,'source':fp((f/(module+'.lean')).read_bytes()),'literal_audit':fp((f/(module+'Audit.lean')).read_bytes()),'stages':j['stages']})
  stages.extend(dict(t,component=key,attempt=f.name,kind='failed_full_compile')for t in j['stages'])
 stages.extend(dict(t,component=key,attempt='successful',kind='checked_current_stage')for t in r['stages'])
 receipts.append({'component':key,'module':module,'source':{'path':key+'/'+module+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+module+'Audit.lean',**fp(a)},'new_object':r['object'],'carrier':carrier,'axioms':r['axioms'],'limits':r['limits'],'stages':r['stages'],'failed_attempts':failures,'full_original_consumer_compiled':False})
 types[key]=json.loads((d/'PUBLIC_TYPES.json').read_text());dd={}
 for n in ast.parse((d/'verify_three_stages.py').read_text()).body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='dependency_objects':dd=ast.literal_eval(n.value)
 assert all(fp(Path(k).read_bytes())['sha256']==v for k,v in dd.items());deps[key]=dd
assert len(stages)==13
scope={'schema':1,'status':'THREE_CHECKED_CONDITIONAL_COLUMN37_COMPONENTS','guards':['full retained SAME A/P/U histories','U26=1','U27=9','U28=12','U29=9','U31=9','P31=16','U32=6','Q32=9','U33=9','U35=9','Q35=0','Q36=1'],'result':'The current return-one subcase forces U37=17 or18, SAME P37=7 or8 with P37+10=U37, matched A37, V>=39/L>=41, and ten exact correlated U/T/R/Q rows. Q37=6 is excluded by the actual future1/6/9 obstruction; U37=18,Q37=9 is excluded by the actual matched-base8 incoming frame.','generic_future':'Pure actual q/B/C with digit-small D: q_i=B_i=1 and all low carries0, q_(i+1)=6 implies q_(i+2) is not9.','same_witnesses_preserved':True,'unconditional_nine_return':False,'whole_selected_branch_exclusion':False,'realizability_claim':False,'full_original_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','global_admission':False,'P196':'UNDECIDED'}
save('SOURCE_SCOPE.json',scope)
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'THREE_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT_PASS','components':receipts,'successful_stage_repetitions':0,'historical_stage_repetitions':0,'global_native_gate_invocations':0,'original_acquisitions':0})
save('PUBLIC_TYPES.json',{'schema':1,'complete_component_public_types':types,'same_history_preserved':True,'literal_audit_complete':True})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'successful_current_stages':9,'failed_full_compile_processes':4,'stages':stages,'total_seconds':sum(x['seconds']for x in stages),'successful_stage_repetitions':0,'historical_imported_stage_repetitions':0,'global_native_gate_invocations':0,'original_acquisitions':0,'compact_decoder_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'all_local_roundtrips_exact':True,'carriers':bins})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_objects_pinned_pre_and_post':True,'checked_current_parent':{'commit':'b9d3556c1da09ad3056f4e6ba7de2c7313dbed56','root':'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-u26-one-zero-return36-20261225','whole97_main_body_readback':True,'sidecar_commit':'0678904b45301fb00b3f6fc7f5c5407b5d6845dd','sidecar_final_readback':'PENDING_GITHUB_403'},'all_new_lemma_sources_unmodified_after_success':True})
save('SCOPE_PHASE_HISTORY.json',{'schema':1,'preparation_scope':'All retained component-local UNCOMPILED_PREPARATION labels describe the historical phase before their actual successful three-stage receipts.','failures':['High37 first compile required private Rows12 unfolding for Decidable synthesis; public theorem and audit unchanged.','The pure future proof first compile required addition-association normalization at the scalar application; public theorem and audit unchanged.','TenRows37 first compile required the already assumed SAME lowA38=backA37 equality in the transfer call.','TenRows37 second compile required closed-index37+1=38 and addition normalization in the incoming emission.'],'all_failed_sources_logs_and_costs_retained':True,'failed_sorryAx_not_admitted':True,'current_Git_publication':'PENDING_SHARED_RATE_LIMIT; no quota bypass or alternative provider used','native_originals_and_global_chain':'No call or change'})
explore=Path('/home/agent/audit-seventeen-one-u26-one-one36-high37-0001/NEXT38_EXPLORATION.json');e=json.loads(explore.read_text())
save('EXPLORATORY_CONTEXT.json',{'schema':1,'status':'LOCAL_EXPLORATION_NOT_A_PROOF','full_local_file':str(explore),'binding':fp(explore.read_bytes()),'summary':{k:v for k,v in e.items()if k!='states'},'formal_authority':'Only the three separately compiled/replayed/imported-audited source statements are mathematical evidence.'})
(P/'README.md').write_text('''# Checked conditional column37 row refinement

The same original A/P/U witnesses and all prior selected-history hypotheses are retained. In the zero-return case Q35=0 followed by Q36=1, the checked column37 component first derives U37=17 or18 and twelve correlated rows. A pure actual-future theorem excludes the q sequence1,6,9. Combined with the same matched-base8 ancestor, two rows are impossible, leaving ten exact correlated rows. The original width and ancestor frame remain: V>=39, L>=41, P37=7 or8, P37+10=U37, and matched A37.

All three current components passed compilation, official replay and complete imported literal audit under60 CPU/60 wall seconds, one CPU,8GiB memory and64MiB stack. Four failed compile attempts and exact normalization-only corrections remain preserved. Successful/imported stages were not repeated. No realizability, unconditional propagation, full selected-branch exclusion, full-original compilation or global admission is asserted. Git publication is pending the shared quota recovery.
''')
texts+=['build_publication.py','SOURCE_SCOPE.json','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SCOPE_PHASE_HISTORY.json','EXPLORATORY_CONTEXT.json','README.md']
assert len(texts)==len(set(texts))
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp((P/n).read_bytes())}for n in texts],'binary_files':[{k:v for k,v in b.items()if k!='raw'}for b in bins],'self_omitted':True})
texts.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',texts)
print(json.dumps({'texts':len(texts),'text_bytes':sum((P/n).stat().st_size for n in texts),'binaries':len(bins),'actual_processes':len(stages),'seconds':sum(x['seconds']for x in stages)}))
