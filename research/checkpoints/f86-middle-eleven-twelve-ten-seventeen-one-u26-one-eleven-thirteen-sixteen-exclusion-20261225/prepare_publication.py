import ast,gzip,hashlib,json,pathlib,re,shutil
P=pathlib.Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[('future','SeventeenOneU26OneThirteenSixteenFutureLower30','audit-seventeen-one-u26-one-thirteen-sixteen-future-lower30-0001'),('obstruction','GrowingNineReflectedObstruction','audit-growing-nine-reflected-obstruction-0001'),('actual','SeventeenOneU26OneElevenThirteenElevenExclusion','audit-seventeen-one-u26-one-eleven-thirteen-eleven-exclusion-0001')]
names=[];bins=[];receipts=[];stages=[];types={};deps={}
for key,module,directory in items:
 d=pathlib.Path('/workspace/scratch')/directory;out=P/key;out.mkdir(exist_ok=True)
 r=json.loads((d/'LEAN_VERIFICATION.json').read_text());s=(d/(module+'.lean')).read_text();a=(d/(module+'Audit.lean')).read_text()
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a)
 assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
 raw=(d/(module+'.olean')).read_bytes();assert fp(raw)==r['object'];z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
 carrier=key+'/'+module+'.olean.gz';P.joinpath(carrier).write_bytes(z);bins.append({'path':carrier,**fp(z),'raw':fp(raw)})
 for q in sorted(d.rglob('*')):
  if q.is_file() and q.suffix in ['.lean','.py','.json','.log']:
   n=str(q.relative_to(d));dest=out/n;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(q,dest);names.append(key+'/'+n)
 failed=[]
 for f in sorted(d.glob('failed_attempt*')):
  q=json.loads((f/'LEAN_VERIFICATION.json').read_text());assert q['status']=='FAILED' and len(q['stages'])==1
  failed.append({'directory':key+'/'+f.name,'source':fp((f/(module+'.lean')).read_bytes()),'audit':fp((f/(module+'Audit.lean')).read_bytes()),'stages':q['stages']})
  stages.extend(dict(x,component=key,attempt=f.name) for x in q['stages'])
 diag=d/'diagnostic_selector/DIAGNOSTIC_RECEIPT.json'
 if diag.exists():
  q=json.loads(diag.read_text());assert q['returncode']==1 and not q['timed_out'];stages.append({'stage':'isolated_selector_diagnostic','component':key,**q})
 stages.extend(dict(x,component=key,attempt='successful') for x in r['stages'])
 receipts.append({'component':key,'module':module,'source':{'path':key+'/'+module+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+module+'Audit.lean',**fp(a)},'new_object':fp(raw),'carrier':carrier,'axioms':r['axioms'],'limits':r['limits'],'stages':r['stages'],'failed_attempts':failed,'full_original_endpoint_compiled':False})
 types[key]={m.group(1):s[m.start():s.index(' := by',m.start())] for m in re.finditer(r'^theorem (\w+)',s,re.M)}
 dep={}
 for node in ast.parse((d/'verify_three_stages.py').read_text()).body:
  if isinstance(node,ast.Assign) and len(node.targets)==1:
   t=node.targets[0]
   if isinstance(t,ast.Name) and t.id=='dependency_objects':dep=ast.literal_eval(node.value)
   if isinstance(t,ast.Subscript) and isinstance(t.value,ast.Name) and t.value.id=='dependency_objects':dep[ast.literal_eval(t.slice)]=ast.literal_eval(node.value)
 assert all(fp(pathlib.Path(q).read_bytes())['sha256']==v for q,v in dep.items());deps[key]=dep
assert len(stages)==12 and sum(x['returncode']==0 for x in stages)==9
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'THREE_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT_PASS','components':receipts,'successful_stage_repetitions':0,'original_provider_calls':0,'global_native_gate_calls':0})
save('PUBLIC_TYPES.json',{'schema':1,'complete_public_headers':types,'literal_audit_scope':'All three imported audits preserve the complete current telescope and literal conclusion. The final actual theorem explicitly retains U28=11,Q28=13,U29=11 as guards and excludes only Q29=16; it does not exclude the Q29=14/15 alternatives.'})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'successful_processes':9,'failed_full_compile_processes':2,'failed_isolated_diagnostic_processes':1,'stages':stages,'total_seconds':sum(x['seconds'] for x in stages),'successful_stage_repetitions':0,'pre_native_diagnostic_driver_hash_typo':{'processes':0,'preserved':'actual/diagnostic_selector/PREFLIGHT_OBSERVATION.json'},'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_checked_pre_and_post_success_stages':True,'current52':{'commit':'cf9feb25ae09afc5b7e36a1076463d1b15b29668','readback':'bca907e65a10c883c31b1eee64c6a4f0b2becd0b'},'all_old_successful_objects_unchanged':True})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_EXACT_CORRELATED_Q29_SIXTEEN_EXCLUSION','same_history':'Complete existing U26=1,U27=9 SAME A/P/U and actual future telescope retained.','guarded_consequence':'U28=11 and Q28=13 and U29=11 imply Q29!=16.','excluded_pair':[[11,3,6,13,1,0,0],[11,4,8,16,1,0,0]],'retained_Q29_alternatives':[14,15],'previous_checked_pairs':52,'remaining_pair_count_as_DATA_consequence':51,'separate_51_pair_theorem_compiled':False,'generic_obstruction':'A growing P row with P_i=9, zero next low P carry, reflected next P carry1 and aligned low/reflected U carries1 cannot also have reflected next T carry1.','entry_hypotheses_not_self_propagating':True,'full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','whole_branch_exclusion':False,'global_admission':False,'P196':'UNDECIDED'})
save('DRAFT_SCOPE_HISTORY.json',{'schema':1,'earlier_proposed_type_was_too_broad':True,'failed_proposed_conclusion':'U28=11 and Q28=13 imply U29!=11.','actual_selector_counterconditions':['U29/T29/R29/Q29=11/3/7/14, reflected30=010','U29/T29/R29/Q29=11/3/7/15, reflected30=011'],'scope_repair':'Add the exact Q29=16 correlated condition to the newly proposed exclusion; retain both other cases.','initial_diagnostic_correction_superseded':'The first failed selector was initially attributed to opaque product equalities. Explicit product simplification did not fix it. The isolated trace established the missing correlation, and CORRELATED_SCOPE_CORRECTION.json records the actual correction.','successful_supplier_statements_changed':False,'failed_compile_sorryAx_is_not_an_accepted_axiom':True,'uncompiled_scope_file_is_historical':'actual/history/precompile_scope/SOURCE_SCOPE.json'})
P.joinpath('README.md').write_text('''# Checked exclusion of one correlated column29 row

The actual Q/B/C/D component proves Q30>=2 when Q27=16,Q28=13,Q29=16 and the retained low-carry frame holds. The index-independent obstruction proves that the growing P emission with P_i=9 and reflected next carry1 cannot coexist with the specified unit U/T carries: the9+1 remainder forces U_(i+1)<=9, hence U_(i+1)=9 and T_(i+1)=0, contradicting the reflected T carry.

The full SAME-history composition applies both facts to U28=11,Q28=13,U29=11,Q29=16. It derives P29=P30=9, the required low/reflected carries and the contradiction at column31. The prior one-port supplies30<V; only31<W and31<L are needed at the final step, so no unproved31<V interior assumption is used. Exactly one of the previously checked52 correlated pairs is excluded. The remaining51 count is a DATA consequence, not a separately compiled51-row theorem or a realizability claim.

Two failed full compilations and one failed isolated selector diagnostic are retained. The initially proposed broader U29 exclusion was not justified: the existing table also allows Q29=14 or15. The final exact correlated statement preserves these two cases. The first product-normalization diagnosis was superseded by the saved selector trace. A diagnostic-driver runtime-hash transcription error was rejected before process dispatch and is separately retained. The checked prior52 theorem and all successful imported objects remain unchanged.

All three current components passed compilation, official replay and complete imported literal audit under one CPU,8GiB address space,64MiB stack and60 CPU/60 wall seconds. No successful stage was repeated, and no global native, original-provider, compact decoder or global verifier action occurred. The full-original consumer remains frozen; P196 is undecided.
''')
names+=['prepare_publication.py','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SOURCE_SCOPE.json','DRAFT_SCOPE_HISTORY.json','README.md']
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in names],'binary_files':[{k:v for k,v in b.items() if k!='raw'} for b in bins],'self_omitted':True});names.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',names)
print(json.dumps({'texts':len(names),'text_bytes':sum(P.joinpath(n).stat().st_size for n in names),'carriers':[{k:v for k,v in x.items() if k!='raw'} for x in bins],'processes':len(stages),'total_seconds':sum(x['seconds'] for x in stages)}))
