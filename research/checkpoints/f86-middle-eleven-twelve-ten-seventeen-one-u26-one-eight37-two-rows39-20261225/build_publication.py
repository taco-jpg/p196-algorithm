from pathlib import Path
import ast,gzip,hashlib,json,shutil,zipfile
P=Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[('future_frames','OneEightOneFutureFrames','/home/agent/audit-one-eight-one-future-frames-0001'),('future_exclusion','OneEightExcludesTwo','/home/agent/audit-one-eight-excludes-two-0001'),('actual_frame38','SeventeenOneU26OneEight37Frame38','/home/agent/audit-seventeen-one-u26-one-eight37-frame38-0001'),('actual_rows39','SeventeenOneU26OneEight37TwoRows39','/home/agent/audit-seventeen-one-u26-one-eight37-tworows39-0001')]
texts=[];bins=[];receipts=[];stages=[];types={};deps={}
for key,module,dn in items:
 d=Path(dn);(P/key).mkdir(exist_ok=True);r=json.loads((d/'LEAN_VERIFICATION.json').read_text())
 s=(d/(module+'.lean')).read_bytes();a=(d/(module+'Audit.lean')).read_bytes();raw=(d/(module+'.olean')).read_bytes()
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a) and r['object']==fp(raw)
 assert r['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864} and len(r['stages'])==3
 for t in r['stages']:
  assert t['returncode']==0 and not t['timed_out'] and t['dependency_objects_unchanged'] and t['object']==r['object']
  assert fp((d/t['log']).read_bytes())['sha256']==t['log_sha256']
 z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
 carrier=key+'/'+module+'.olean.gz';(P/carrier).write_bytes(z);bins.append({'path':carrier,**fp(z),'raw':fp(raw)})
 for q in sorted(d.rglob('*')):
  if q.is_file() and q.suffix in ['.lean','.py','.json','.log','.txt']:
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
assert len(stages)==15
save('SOURCE_SCOPE.json',{'schema':1,'status':'FOUR_CHECKED_CONDITIONAL_COLUMN39_COMPONENTS','guards':['full retained SAME A/P/U histories','U26=1','U27=9','U28=12','U29=9','U31=9','P31=16','U32=6','Q32=9','U33=9','U35=9','Q35=0','Q36=1','Q37=8'],'actual_result':'This exact surviving history forces P38=10, U/T/R/Q38=9/9/0/1, then exactly two column39 rows: P39=4, matched A39 base2, U/T/R/Q39=5/11/4/8 and reflected cuts010; or P39=5, matched A39 base3, U/T/R/Q39=6/13/8/17 and reflected cuts011. V>=41/L>=43, lowUTR40=010, and the same B/C double-nine future frame are retained.','generic_results':['An actual q/B/C small-D frame with q_i=B_i=1 and zero low carries, followed by q_(i+1)=8, excludes q_(i+2)=2.','The same frame followed by q_(i+2)=1 establishes B=C=9, lowB/C=0 and both reflected next carries1 at that index.','A double-nine frame with q_i=1 and lowq_i=0 forces q_(i+1)=8 or17 and preserves the B/C frame; the q_i=1 antecedent is not retained.'],'same_witnesses_preserved':True,'unconditional_propagation':False,'whole_selected_branch_exclusion':False,'realizability_claim':False,'full_original_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','global_admission':False,'P196':'UNDECIDED'})
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'FOUR_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT_PASS','components':receipts,'successful_stage_repetitions':0,'historical_stage_repetitions':0,'global_native_gate_invocations':0,'original_acquisitions':0})
save('PUBLIC_TYPES.json',{'schema':1,'complete_component_public_types':types,'same_history_preserved':True,'literal_audit_complete':True})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'successful_current_stages':12,'failed_full_compile_processes':3,'stages':stages,'total_seconds':sum(x['seconds']for x in stages),'successful_stage_repetitions':0,'historical_imported_stage_repetitions':0,'global_native_gate_invocations':0,'original_acquisitions':0,'compact_decoder_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'all_local_roundtrips_exact':True,'carriers':bins})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_objects_pinned_pre_and_post':True,'checked_current_parent':{'local_packet':'/home/agent/audit-u26-one-one36-tenrows37-components-0001','library_id':'libfile_b250499292f081919498479ba55e7503','library_version':0,'archive_bytes':1219397,'archive_sha256':'cd8a05f673e0d77c4611d118795ba193f2dbd4f5b4bf0009397171e278e96a11','Git_publication':'PENDING_SHARED_QUOTA'},'all_new_lemma_sources_unmodified_after_success':True})
save('SCOPE_PHASE_HISTORY.json',{'schema':1,'preparation_scope':'All retained component-local UNCOMPILED_PREPARATION labels describe the historical phase before the actual successful three-stage receipts.','failures':['The first pure future-frame compile failed Decidable synthesis for the closed finite_pair.','Adding dsimp only in the second attempt still failed the same typeclass synthesis. The successful third source places synthInstance.maxSize4096 locally around that private theorem. CPU/wall/memory/stack/affinity limits are unchanged.','The pure future exclusion first compile required associating i+2+1 into i+3 before its final carry contradiction.'],'preexecution_note':'Before the first actual TwoRows39 compile, two disjunction branches were written separately so each simplification uses only its own branch-local equality. No failed execution is claimed for that preparation edit.','all_failed_sources_logs_and_costs_retained':True,'failed_sorryAx_not_admitted':True,'current_Git_publication':'PENDING_SHARED_RATE_LIMIT; no quota bypass or alternate provider used','native_originals_and_global_chain':'No call or change'})
(P/'README.md').write_text('''# Checked conditional column39 refinement

Four new components retain the exact same actual A/P/U and Q/B/C histories. Under the previously checked return conditions and Q37=8, they establish the column38 frame and then exactly two column39 rows, together with the same matched A39 ancestor, V>=41/L>=43 and the actual future double-nine frame. Both rows remain conditional possibilities; no realization, unconditional propagation or full-branch exclusion is asserted.

All four components passed compilation, official replay and complete imported literal audit under60 CPU/60 wall seconds, one CPU,8GiB memory and64MiB stack. Three failed compile attempts, exact corrected sources, original logs and costs are preserved. No successful stage or historical imported stage was repeated. The full original196 consumer and global admitted pool remain unchanged. Git publication is pending the shared quota recovery; this local packet preserves complete sources, audit types, attempt records and exact gzip object carriers.
''')
texts+=['build_publication.py','SOURCE_SCOPE.json','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SCOPE_PHASE_HISTORY.json','README.md']
assert len(texts)==len(set(texts))
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp((P/n).read_bytes())}for n in texts],'binary_files':[{k:v for k,v in b.items()if k!='raw'}for b in bins],'self_omitted':True})
texts.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',texts)
archive=P/'P196_Audit_U26One_Checked_Column39_Recovery_2026-12-23_0001.zip'
members=texts+['PUBLICATION_TEXT_FILES.json']+[b['path']for b in bins]
with zipfile.ZipFile(archive,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9)as z:
 for n in members:z.writestr(n,(P/n).read_bytes())
with zipfile.ZipFile(archive)as z:
 assert len(z.infolist())==len(members) and len(set(z.namelist()))==len(members) and z.testzip()is None
 for n in members:assert z.read(n)==(P/n).read_bytes()
save('LOCAL_ARCHIVE_READBACK.json',{'schema':1,'status':'PASS_ALL_COMPLETE_MEMBERS','archive':{'path':str(archive),**fp(archive.read_bytes())},'members':len(members),'whole_member_reads':len(members),'all_four_object_gzip_roundtrips':True,'Git_publication':'PENDING_SHARED_QUOTA'})
print(json.dumps({'texts':len(texts),'text_bytes':sum((P/n).stat().st_size for n in texts),'binaries':len(bins),'actual_processes':len(stages),'seconds':sum(x['seconds']for x in stages),'archive':fp(archive.read_bytes()),'members':len(members)}))
