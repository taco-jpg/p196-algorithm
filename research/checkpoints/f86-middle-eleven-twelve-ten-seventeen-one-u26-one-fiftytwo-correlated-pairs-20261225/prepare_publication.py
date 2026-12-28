import ast,gzip,hashlib,json,pathlib,re,shutil
P=pathlib.Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[
 ('one_port','OneDoubleGrowthPort','audit-same-one-double-growth-port-0001'),
 ('eleven21','SeventeenOneU26OneEleven28TwentyOneRows29','audit-seventeen-one-u26-one-eleven28-twentyone29-0001'),
 ('future_tails','SeventeenOneU26OneFourFutureTails30','audit-seventeen-one-u26-one-four-future-tails30-0001'),
 ('eleven20','SeventeenOneU26OneEleven28TwentyRows29','audit-seventeen-one-u26-one-eleven28-twenty29-0001'),
 ('two_port','TwoDoubleGrowthPort','audit-same-two-double-growth-port-0001'),
 ('future_lower','SeventeenOneU26OneNineTwoFutureLower30','audit-seventeen-one-u26-one-nine-two-future-lower30-0001'),
 ('twelve16','SeventeenOneU26OneTwelve28SixteenRows29','audit-seventeen-one-u26-one-twelve28-sixteen29-0001'),
 ('combined52','SeventeenOneU26OneFiftyTwoPairs2829','audit-seventeen-one-u26-one-fiftytwo-pairs-0001')]
names=[];bins=[];components=[];stages=[];types={};deps={}
for key,module,directory in items:
 d=pathlib.Path('/workspace/scratch')/directory;out=P/key;out.mkdir(exist_ok=True)
 r=json.loads((d/'LEAN_VERIFICATION.json').read_text());s=(d/(module+'.lean')).read_text();a=(d/(module+'Audit.lean')).read_text()
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a)
 assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
 assert r['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
 raw=(d/(module+'.olean')).read_bytes();assert fp(raw)==r['object']
 z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
 carrier=key+'/'+module+'.olean.gz';P.joinpath(carrier).write_bytes(z);bins.append({'path':carrier,**fp(z),'raw':fp(raw)})
 for q in sorted(d.rglob('*')):
  if q.is_file() and q.suffix in ['.lean','.py','.json','.log']:
   n=str(q.relative_to(d));dest=out/n;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(q,dest);names.append(key+'/'+n)
 failed=[]
 for f in sorted(d.glob('failed_attempt*')):
  q=json.loads((f/'LEAN_VERIFICATION.json').read_text());assert q['status']=='FAILED'
  assert len(q['stages'])==1 and q['stages'][0]['stage']=='compile' and q['stages'][0]['returncode']!=0
  failed.append({'directory':key+'/'+f.name,'source':fp((f/(module+'.lean')).read_bytes()),'audit':fp((f/(module+'Audit.lean')).read_bytes()),'stages':q['stages']})
  stages += [dict(x,component=key,attempt=f.name) for x in q['stages']]
 stages += [dict(x,component=key,attempt='successful') for x in r['stages']]
 for x in r['stages']:
  assert fp((d/x['log']).read_bytes())['sha256']==x['log_sha256']
  assert x['object']==r['object'] and x['resource_evidence']['cpu']==[60,60] and x['resource_evidence']['memory']==[8589934592,8589934592] and len(x['resource_evidence']['affinity'])==1
 components.append({'component':key,'module':module,'source':{'path':key+'/'+module+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+module+'Audit.lean',**fp(a)},'new_object':fp(raw),'carrier':carrier,'stages':r['stages'],'axioms':r['axioms'],'limits':r['limits'],'failed_attempts':failed,'full_original_endpoint_compiled':False})
 tt={}
 for m in re.finditer(r'^theorem (\w+)',s,re.M):tt[m.group(1)]=s[m.start():s.index(' := by',m.start())]
 for f in sorted(d.glob('failed_attempt*')):
  old=(f/(module+'.lean')).read_text()
  oldheads={m.group(1):old[m.start():old.index(' := by',m.start())] for m in re.finditer(r'^theorem (\w+)',old,re.M)}
  assert oldheads==tt
 types[key]={'complete_public_headers':tt,'audit':fp(a),'all_failed_public_headers_equal_current':True}
 dep={}
 for node in ast.parse((d/'verify_three_stages.py').read_text()).body:
  if isinstance(node,ast.Assign) and len(node.targets)==1:
   t=node.targets[0]
   if isinstance(t,ast.Name) and t.id=='dependency_objects':dep=ast.literal_eval(node.value)
   if isinstance(t,ast.Subscript) and isinstance(t.value,ast.Name) and t.value.id=='dependency_objects':dep[ast.literal_eval(t.slice)]=ast.literal_eval(node.value)
 assert all(fp(pathlib.Path(q).read_bytes())['sha256']==v for q,v in dep.items());deps[key]=dep
assert len(stages)==30 and sum(x['returncode']!=0 for x in stages)==6
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'EIGHT_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT_PASS','components':components,'successful_stage_repetitions':0,'original_provider_calls':0,'global_native_gate_calls':0})
save('PUBLIC_TYPES.json',{'schema':1,'components':types,'literal_audit_scope':'All eight audits reproduce their complete public telescope and conclusion. The three necessary-row reductions expand their 21,20,16 lists; the final audit expands all52 full column28/29 row pairs and retains the prior width and SAME A/P carry consequences.'})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'successful_processes':24,'failed_compile_processes':6,'stages':stages,'total_seconds':sum(x['seconds'] for x in stages),'successful_stage_repetitions':0,'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0,'failed_audit_processes':0,'failed_replay_processes':0,'pre_source_selector_observation':'The first eleven21 builder selected the107-row exploratory superset rather than the checked83 literal. Its count assertion stopped before any source or native attempt. Exact builder and observation are preserved. No exploratory row set is treated as a checked theorem.'})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_checked_pre_and_post_stages':True,'checked_ten16':{'commit':'fd0d0484a95e04841a3cc0a778298aa58768783a','readback':'318154275b9820b9dd9dae413ff8137f64f0bdb8'},'checked83':{'commit':'a941bc2d41294f4decc354ebcad6eea37747bd92','readback':'b5b9464df82d1acdbd9e929b981931546be8b9fd'},'separate_four30':{'commit':'484809f178062087c914cb87307cc4526513bb67','readback':'75eb84e0403c66b245cf732d5e3eece8039c3639'},'historical_local_extra_LF_qualification':'The already-qualified Forward27 and Bounds29 source materializations have one extra terminal LF. Their exact imported objects remain pinned and were not rebuilt.'})
reduction=json.loads((P/'combined52/EXACT_ROW_REDUCTION.json').read_text())
save('CORRELATED_PAIRS.json',{'schema':1,**reduction,'all52_pairs_proved_by_current_native_theorem':True,'realizability_asserted':False})
save('FAILURE_HISTORY.json',{'schema':1,'all_six_failed_compiles_retained':True,'events':[
 {'component':'one_port','attempt':'failed_attempt1','finding':'Boundary carry index (i+1)+1 versus i+2 required explicit normalization. The unused audit application was also completed before any audit invocation; the complete public type stayed exact.'},
 {'component':'eleven21','attempt':'failed_attempt1','finding':'Missing exact OneDoubleGrowthPort directory in LEAN_PATH; source/audit unchanged. The corrected runner pins that object before its preflight loop.'},
 {'component':'eleven21','attempt':'failed_attempt2','finding':'Private scalar lemma omitted the bound u<=18. Existing actual admissibility supplies it; the private signature/caller were strengthened, public theorem and audit unchanged.'},
 {'component':'future_tails','attempt':'failed_attempt1','finding':'Closed finite decision required unfolding private good before decide; public statement and audit unchanged.'},
 {'component':'eleven20','attempt':'failed_attempt1','finding':'Private pair projection selected a nested conjunction; changed to the exact two scalar equality projections, with public type/audit unchanged.'},
 {'component':'twelve16','attempt':'failed_attempt1','finding':'A private scalar conclusion q=9 was too strong: u=12 alternatives also satisfy its incoming cut hypotheses. The repaired private lemma proves q<=9 and the separately checked actual future lemma proves10<=q, preserving the complete public conclusion and audit.'}],
 'pre_native_preparation_failures':'The count-selector assertion is retained separately and consumed no Lean process. All successful objects/stages are preserved without repeats.'})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_SAME_HISTORY_FIFTYTWO_CORRELATED_PAIRS','scope':'Existing Root64 Q1 source lane, U26=1 and U27=9 under all retained SAME A/P/U and actual Q/B/C/D assumptions.','full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','whole_branch_exclusion':False,'self_propagating_induction_frame':False,'global_admission':False,'P196':'UNDECIDED'})
P.joinpath('README.md').write_text('''# Checked52 correlated column28/29 pairs in the SAME U26=1,U27=9 history

The new generic one- and two-double-growth ports retain the SAME actual A/P witnesses. They impose successor bounds from P_i=1 or2 and A_i=11 or12. The one-port handles its finite-width boundary explicitly; the two-port uses only the valid P-emission index and keeps the V=i+2 boundary available. Neither port asserts its own hypotheses propagate.

Two actual Q/B/C/D future components exclude four selected Q28/Q29/Q30 tails and prove Q30>=10 when Q28=9,Q29=2. Combined with the existing actual ancestry and reflected U/T/R carry equations, they reduce the U28=11 alternatives from29 to21 and then20, and the U28=12 alternatives from20 to16. The earlier checked U28=10 reduction retains16 alternatives. The final new theorem joins all three under the unchanged complete actual-history telescope, retaining width and SAME A/P carry conclusions and proving membership in an explicit52-pair list. Its imported audit writes all52 full correlated pairs.

Eight new components passed compilation, official replay and imported literal audit. Six earlier failed compilations, all exact source/runner repairs, a pre-source count-selector failure, and every stage duration are retained. No successful stage was repeated. Every actual process used the pinned runtime/Foundation, one CPU,8GiB address space,64MiB stack and60 CPU/60 wall seconds. Imported objects were checked before and after each stage.

These are necessary conditional restrictions. The52 rows are not asserted realizable, and no whole-branch contradiction or self-propagating induction invariant is claimed. The full-original consumer and global native gates remain unchanged. No original-provider acquisition, compact decoder or global success verifier was invoked. P196 remains undecided.
''')
names+=['prepare_publication.py','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','CORRELATED_PAIRS.json','FAILURE_HISTORY.json','SOURCE_SCOPE.json','README.md','PUBLICATION_DATA_OBSERVATIONS.json']
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in names],'binary_files':[{k:v for k,v in b.items() if k!='raw'} for b in bins],'self_omitted':True});names.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',names)
print(json.dumps({'texts':len(names),'text_bytes':sum(P.joinpath(n).stat().st_size for n in names),'carriers':[{k:v for k,v in x.items() if k!='raw'} for x in bins],'processes':len(stages),'total_seconds':sum(x['seconds'] for x in stages)}))
