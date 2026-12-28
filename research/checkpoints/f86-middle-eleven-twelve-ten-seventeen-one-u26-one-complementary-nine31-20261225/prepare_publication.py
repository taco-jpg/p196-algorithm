from pathlib import Path
import ast,gzip,json,hashlib,shutil,re
P=Path(__file__).resolve().parent
def fp(x):
 if isinstance(x,str):x=x.encode()
 return {'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[('seven_step','ComplementaryNineSevenStep','audit-complementary-nine-seven-step-0001'),('entry30','SeventeenOneU26OneTwelveNineEntry30','audit-seventeen-one-u26-one-twelve-nine-entry30-0001'),('future_step','ComplementaryFutureNineStep','audit-complementary-future-nine-step-0001'),('rows31','SeventeenOneU26OneComplementaryRows31','audit-seventeen-one-u26-one-complementary-rows31-0001')]
texts=[];bins=[];receipts=[];stages=[];types={};deps={};phase=[]
for key,module,directory in items:
 d=Path('/workspace/scratch')/directory;out=P/key;out.mkdir(exist_ok=True)
 r=json.loads((d/'LEAN_VERIFICATION.json').read_text());s=(d/(module+'.lean')).read_text();a=(d/(module+'Audit.lean')).read_text()
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a)
 assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
 raw=(d/(module+'.olean')).read_bytes();assert fp(raw)==r['object'];z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
 carrier=key+'/'+module+'.olean.gz';P.joinpath(carrier).write_bytes(z);bins.append({'path':carrier,**fp(z),'raw':fp(raw),'kind':'checked-object-gzip'})
 for q in sorted(d.rglob('*')):
  if q.is_file() and q.suffix in ['.lean','.py','.json','.log'] and q.name!='NEXT_PHASE_EXPLORATION.json':
   name=key+'/'+str(q.relative_to(d));dest=P/name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(q,dest);texts.append(name)
 failed=[]
 for f in sorted(d.glob('failed_attempt*')):
  x=json.loads((f/'LEAN_VERIFICATION.json').read_text());assert x['status']=='FAILED' and len(x['stages'])==1
  failed.append({'directory':key+'/'+f.name,'source':fp((f/(module+'.lean')).read_bytes()),'audit':fp((f/(module+'Audit.lean')).read_bytes()),'stages':x['stages']})
  stages.extend(dict(t,component=key,attempt=f.name,kind='failed_full_compile') for t in x['stages'])
 diag=d/'diagnostic_scalar_prefix/DIAGNOSTIC_RECEIPT.json'
 if diag.exists():
  x=json.loads(diag.read_text());assert x['returncode']==0 and x['no_object_requested'];stages.append({'component':key,'kind':'successful_prefix_diagnostic',**x})
 stages.extend(dict(t,component=key,attempt='successful',kind='checked_current_stage') for t in r['stages'])
 receipts.append({'component':key,'module':module,'source':{'path':key+'/'+module+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+module+'Audit.lean',**fp(a)},'new_object':fp(raw),'carrier':carrier,'axioms':r['axioms'],'limits':r['limits'],'stages':r['stages'],'failed_attempts':failed,'full_original_consumer_compiled':False})
 types[key]={m.group(1):s[m.start():s.index(' := by',m.start())] for m in re.finditer(r'^theorem (\w+)',s,re.M)}
 x={}
 for node in ast.parse((d/'verify_three_stages.py').read_text()).body:
  if isinstance(node,ast.Assign) and len(node.targets)==1:
   t=node.targets[0]
   if isinstance(t,ast.Name) and t.id=='dependency_objects':x=ast.literal_eval(node.value)
   if isinstance(t,ast.Subscript) and isinstance(t.value,ast.Name) and t.value.id=='dependency_objects':x[ast.literal_eval(t.slice)]=ast.literal_eval(node.value)
 assert all(fp(Path(k).read_bytes())['sha256']==v for k,v in x.items());deps[key]=x
 phase.append({'component':key,'preparation_scope_file':key+'/SOURCE_SCOPE.json','current_status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','interpretation':'The retained SOURCE_SCOPE status is the exact pre-execution preparation phase. The current stage receipt and this complete publication report establish the later actual success; no preparation status negates that evidence.'})
# Preserve the bounded exploration as a complete compressed DATA-only supporting file.
e=Path('/workspace/scratch/audit-complementary-nine-seven-step-0001/NEXT_PHASE_EXPLORATION.json').read_bytes();z=gzip.compress(e,compresslevel=9,mtime=0);assert gzip.decompress(z)==e
ep='seven_step/NEXT_PHASE_EXPLORATION.json.gz';P.joinpath(ep).write_bytes(z);bins.append({'path':ep,**fp(z),'raw':fp(e),'kind':'exploratory-json-gzip'})
# The Root-authored general P11 ancestor theorem is reused unchanged, without invoking its old stages.
root=Path('/workspace/scratch/root64-uniform-nine-phase-transitions');ref=P/'reference';ref.mkdir(exist_ok=True)
rr=json.loads((root/'LEAN_VERIFICATION.json').read_text());assert rr['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert fp((root/'UniformNinePhaseTransitions.lean').read_bytes())==rr['source']
assert fp((root/'UniformNinePhaseTransitionsAudit.lean').read_bytes())==rr['audit']
assert fp((root/'UniformNinePhaseTransitions.olean').read_bytes())==rr['object']
for n in ['UniformNinePhaseTransitions.lean','UniformNinePhaseTransitionsAudit.lean','LEAN_VERIFICATION.json','INPUT_OBJECT_BINDINGS.json','PUBLIC_INTERFACES.json','COMPONENT_REPORT.json']:
 shutil.copy2(root/n,ref/n);texts.append('reference/'+n)
save('ROOT_P11_API_REUSE.json',{'schema':1,'author':'Root','used_public_api':'P196.Research.UniformNinePhaseTransitions.same_eleven_nine_ancestor_port','source':rr['source'],'audit':rr['audit'],'object':rr['object'],'complete_saved_source_audit_receipt_and_interfaces':'reference/','application':'Only the general same-ancestor P11 theorem at matched base7. Its base8/base6 exceptional branches are contradicted by7. The standard RunFrame/P16 preservation theorem is not used.','root_stages_repeated':0,'fresh_source_review_claim':False})
assert len(stages)==18 and sum(x['kind']=='checked_current_stage' for x in stages)==12 and sum(x['kind']=='failed_full_compile' for x in stages)==5
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'FOUR_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT_PASS','components':receipts,'successful_current_stage_repetitions':0,'original_acquisitions':0,'global_native_gate_invocations':0})
save('PUBLIC_TYPES.json',{'schema':1,'complete_public_headers':types,'literal_audit_scope':'Each imported audit retains the complete current telescope and literal conclusion. The rows31 audit expands all17 row tuples explicitly.'})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'successful_current_stages':12,'failed_full_compile_processes':5,'successful_prefix_diagnostic_processes':1,'stages':stages,'total_seconds':sum(x['seconds'] for x in stages),'successful_current_stage_repetitions':0,'historical_imported_stages_repeated':0,'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_local_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_objects_pinned_pre_post_current_stages':True,'current52':{'commit':'cf9feb25ae09afc5b7e36a1076463d1b15b29668','readback':'bca907e65a10c883c31b1eee64c6a4f0b2becd0b'},'root_P11_reuse':'ROOT_P11_API_REUSE.json'})
save('SCOPE_PHASE_HISTORY.json',{'schema':1,'components':phase,'future_timeout_qualification':'The first future-step compilation timed out at60.029791729 seconds with empty log. The exact isolated private scalar prefix then completed in1.797948737 seconds. No within-tactic hotspot is claimed. Seven small arithmetic helpers, explicit bounds and a direct calc were introduced; the following constructor-scope correction is also preserved. All public types and literal audits remained unchanged.'})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_CONDITIONAL_COMPLEMENTARY_NINE_ADVANCE','selected_actual_guard':['U26=1','U27=9','U28=12','U29=9'],'same_history':'All existing50 actual A/P/U and Q/B/C/D hypotheses remain unchanged in both actual composition theorems.','entry30':'P29=7 and matched A29 base4 force P30=11, matched A30 base7, U/T/R/Q30=9, lowUTR30=101 and reflectedUTR31=010, with V>=32 and L>=34.','future_invariant':'For either reflected-q polarity, continuing with q=9 preserves that polarity, lowq=1, lowB=0 and lowC=1-b. This is conditional preservation, not a proof that q must remain9.','row31_count':17,'if_U31_nine':'U/T/R/Q31=9; P31=7 with reflectedP31=0 or P31=16 with reflectedP31=1; SAME lowA32=reflectedA31 and A31+7=P31+9*reflectedA31.','standard_Root_frame_distinct':True,'unconditional_nine_propagation':False,'whole_branch_exclusion':False,'realizability_claim':False,'full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','global_admission':False,'P196':'UNDECIDED'})
P.joinpath('README.md').write_text('''# Checked complementary-nine continuation through column31

The first index-independent theorem advances the complementary low101/reflected010 U/T/R nine frame from P_i=7 and SAME matched A base4. It forces P_next=11, matched A_next base7 and another triple-nine column, with the finite-width increase i+2<V proved from the same A0=9 symmetry. The actual U26=1,U27=9,U28=12,U29=9 composition supplies that frame at29 and obtains V>=32,L>=34 and exact column30 data.

The second generic theorem treats the actual growing q and nongrowing B/C/D history. It keeps the reflected-q polarity explicit and excludes next q values3,8,12,17. If the next q equals9, the same polarity and low-carry frame are retained. This differs from Root's standard future-nine polarity and does not borrow that frame.

The complete same-history composition gives17 exact correlated rows at31. In its U31=9 subcase it reuses Root's checked general P11 ancestor theorem, forcing P31=7 or16 and the matching A31 equation; the incompatible base8/base6 exceptions disappear at the actual base7. The future polarity is also preserved. This is a conditional uniform mechanism plus exact actual entry, not unconditional propagation, branch closure or a realizability assertion.

Four new components passed compilation, official replay and full imported literal audits under60 CPU/60 wall seconds, one CPU,8GiB address space and64MiB stack. Five failed full compilations and one successful scalar-prefix diagnostic are retained, including the60-second empty-log timeout and every subsequent exact correction. The component-local UNCOMPILED scope files belong to the preserved preparation phase; current successful receipts are separate. No successful stage, historical imported proof stage, original acquisition, compact decoder or global native gate was repeated. The full original consumer remains frozen and P196 remains undecided.
''')
texts+=['prepare_publication.py','ROOT_P11_API_REUSE.json','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SCOPE_PHASE_HISTORY.json','SOURCE_SCOPE.json','README.md']
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in texts],'binary_files':[{k:v for k,v in x.items() if k not in ['raw','kind']} for x in bins],'self_omitted':True});texts.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',texts)
print(json.dumps({'texts':len(texts),'text_bytes':sum(P.joinpath(n).stat().st_size for n in texts),'binary_files':len(bins),'binary_bytes':sum(x['bytes'] for x in bins),'processes':len(stages),'total_seconds':sum(x['seconds'] for x in stages)}))
