import ast,gzip,hashlib,json,pathlib,re,shutil
P=pathlib.Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[('matched','ZeroDoubleGrowthMatchedNext','/workspace/scratch/audit-same-zero-double-growth-matched-0001'),('future','SeventeenOneU26OneFourNineFuture30','/workspace/scratch/audit-seventeen-one-u26-one-q28-four-nine-future30-0001'),('actual','SeventeenOneU26OneTenFourFour30','/workspace/scratch/audit-seventeen-one-u26-one-ten-four-four30-0001')]
names=[];bins=[];components=[];stages=[];types={};deps={}
for key,module,directory in items:
 d=pathlib.Path(directory);out=P/key;out.mkdir(exist_ok=True)
 r=json.loads((d/'LEAN_VERIFICATION.json').read_text());s=(d/(module+'.lean')).read_text();a=(d/(module+'Audit.lean')).read_text()
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a)
 assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
 assert not list(d.glob('failed_attempt*'))
 raw=(d/(module+'.olean')).read_bytes();assert fp(raw)==r['object']
 z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
 carrier=key+'/'+module+'.olean.gz';P.joinpath(carrier).write_bytes(z);bins.append({'path':carrier,**fp(z),'raw':fp(raw)})
 local=[module+'.lean',module+'Audit.lean','build_source.py','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']
 for n in local:shutil.copy2(d/n,out/n);names.append(key+'/'+n)
 stages += [dict(x,component=key) for x in r['stages']]
 components.append({'component':key,'module':module,'source':{'path':key+'/'+module+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+module+'Audit.lean',**fp(a)},'new_object':fp(raw),'carrier':carrier,'stages':r['stages'],'axioms':r['axioms'],'limits':r['limits'],'failed_processes':0,'full_original_endpoint_compiled':False})
 tt={}
 for m in re.finditer(r'^theorem (\w+)',s,re.M):tt[m.group(1)]=s[m.start():s.index(' := by',m.start())]
 types[key]={'complete_public_headers':tt,'audit':fp(a)}
 dep={}
 for node in ast.parse((d/'verify_three_stages.py').read_text()).body:
  if isinstance(node,ast.Assign) and len(node.targets)==1:
   target=node.targets[0]
   if isinstance(target,ast.Name) and target.id=='dependency_objects':dep=ast.literal_eval(node.value)
   if isinstance(target,ast.Subscript) and isinstance(target.value,ast.Name) and target.value.id=='dependency_objects':dep[ast.literal_eval(target.slice)]=ast.literal_eval(node.value)
 assert all(fp(pathlib.Path(q).read_bytes())['sha256']==v for q,v in dep.items())
 deps[key]=dep
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'THREE_COMPONENTS_COMPILE_REPLAY_IMPORTED_LITERAL_AUDIT_PASS','components':components,'successful_stage_repetitions':0,'original_provider_calls':0,'global_native_gate_calls':0})
save('PUBLIC_TYPES.json',{'schema':1,'components':types,'audit_expansion':'Each imported audit preserves the complete public telescope and conclusion. The actual-history audit explicitly writes all four correlated rows and predecessor alternatives.'})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'failed_processes':0,'stages':stages,'total_seconds':sum(x['seconds'] for x in stages),'successful_stage_repetitions':0,'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0,'pre_dispatch_observation':'One earlier multi-tool source-writing cell was aborted before dispatch; a subsequent filesystem check found no component directory, source, object or native report. Its successful replacement began the first actual native attempt. The final component session output was collected after context compaction without rerunning any stage.'})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_checked_pre_and_post_stages':True,'immediate_actual_sixteen_rows':{'commit':'fd0d0484a95e04841a3cc0a778298aa58768783a','readback':'318154275b9820b9dd9dae413ff8137f64f0bdb8'},'actual_exclusion':{'commit':'d7e14958637fb7703cff1742fd83ded983041b7f','readback':'7b26abc455966c9e0edb33b556c5e805f02cc241'},'correlated_pairs':{'commit':'a941bc2d41294f4decc354ebcad6eea37747bd92','readback':'b5b9464df82d1acdbd9e929b981931546be8b9fd'},'historical_local_extra_LF_qualification':'The existing Forward27 and Bounds29 extra terminal-LF materializations remain qualified; their exact imported objects were not rebuilt.'})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_MATCHED_PORT_FUTURE_RESTRICTION_AND_ACTUAL_FOUR_ROWS','scope':'Existing Root64 Q1 source claim. The actual-history theorem retains all prior SAME A/P/U and Q/B/C/D hypotheses, then assumes U28=10,Q28=4,U29=4.','full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','whole_branch_exclusion':False,'self_propagating_induction_frame':False,'global_admission':False,'P196':'UNDECIDED'})
save('CORRELATED_ROWS.json',{'schema':1,'guards':{'U28':10,'Q28':4,'U29':4},'same_ancestor_frame':['31<=V','32<=L','P29=4','A29=3+9*backA29','lowA30=backA29','lowP30=0','backP29=0'],'rows':[{'P30':[3,12],'U30':7,'T30':14,'R30':9,'Q30':9,'backUTR31':[0,1,1]},{'P30':[4,13],'U30':8,'T30':17,'R30':14,'Q30':9,'backUTR31':[1,0,1]},{'P30':[5],'U30':9,'T30':18,'R30':17,'Q30':14,'backUTR31':[0,1,0]},{'P30':[5],'U30':9,'T30':18,'R30':17,'Q30':15,'backUTR31':[0,1,1]}],'realizability_asserted':False,'scope_qualification':'This is the checked actual-history continuation of one of the sixteen column29 alternatives. It neither claims these four rows are realizable nor closes the other fifteen alternatives.'})
P.joinpath('README.md').write_text('''# Checked matched ancestor port and four actual column30 cases

The first component strengthens the existing zero double-growth port with exact SAME A/P witness information. Under the same A_i=10 and P_i=0 entry, values3..8 of U_(i+1) give P_(i+1)=U_(i+1), zero reflected/next low P carries, and A_(i+1)+1=U_(i+1)+9*backA_(i+1) with matching next low A carry. This is index independent but does not claim its own entry hypotheses propagate.

The second component uses the actual growing Q and nongrowing B/C/D chain. From Q27=16,Q28=4,Q29=9 and the retained low-carry frame, smallness of actual D29/D30 forces Q30=9 or14..16.

The third component joins both results to the complete existing SAME A/P/U theorem. Under U28=10,Q28=4,U29=4 it derives V>=31, the exact A29/P29 frame and four correlated column30 cases. The audit writes the full public telescope and all four row alternatives explicitly. All three components passed their first compilation, official replay and imported literal audit. The nine native processes used one CPU,8GiB memory,64MiB stack and60 CPU/60 wall seconds each. All imported objects were pinned before and after each stage. No original provider, compact decoder, global native gate, old proof replay or unchanged full consumer was invoked.

The components are conditional isolated results, not a full-original endpoint compilation, branch contradiction, realizability assertion or self-propagating induction invariant. P196 remains undecided.
''')
names+=['prepare_publication.py','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SOURCE_SCOPE.json','CORRELATED_ROWS.json','README.md']
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in names],'binary_files':[{k:v for k,v in b.items() if k!='raw'} for b in bins],'self_omitted':True})
names.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',names)
print(json.dumps({'texts':len(names),'carriers':[{k:v for k,v in x.items() if k!='raw'}for x in bins],'components':[{'component':x['component'],'source':x['source'],'object':x['new_object']}for x in components],'processes':len(stages),'total_seconds':sum(x['seconds'] for x in stages)}))
