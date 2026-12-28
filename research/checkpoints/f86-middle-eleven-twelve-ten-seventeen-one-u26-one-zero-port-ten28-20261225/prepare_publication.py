import ast,gzip,hashlib,json,pathlib,re,shutil
P=pathlib.Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[('uniform','ZeroDoubleGrowthPort','/workspace/scratch/audit-same-zero-double-growth-port-0001'),('actual','SeventeenOneU26OneTen28SixteenRows29','/workspace/scratch/audit-seventeen-one-u26-one-ten28-sixteen29-0001')]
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
 local=[module+'.lean',module+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']
 if key=='actual':local+=['build_source.py','EXACT_ROW_REDUCTION.json']
 for n in local:
  shutil.copy2(d/n,out/n);names.append(key+'/'+n)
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
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'BOTH_COMPONENTS_COMPILE_REPLAY_IMPORTED_LITERAL_AUDIT_PASS','components':components,'successful_stage_repetitions':0,'original_provider_calls':0,'global_native_gate_calls':0})
save('PUBLIC_TYPES.json',{'schema':1,'components':types,'audit_expansion':'The index-independent theorem has its exact complete type. The actual-history audit expands TenSurvivors29 into all sixteen explicit correlated tuples.'})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'failed_processes':0,'stages':stages,'total_seconds':sum(x['seconds'] for x in stages),'successful_stage_repetitions':0,'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_checked_pre_and_post_stages':True,'immediate_actual_exclusion':{'commit':'d7e14958637fb7703cff1742fd83ded983041b7f','readback':'7b26abc455966c9e0edb33b556c5e805f02cc241'},'correlated_pairs':{'commit':'a941bc2d41294f4decc354ebcad6eea37747bd92','readback':'b5b9464df82d1acdbd9e929b981931546be8b9fd'},'historical_local_extra_LF_qualification':'The existing Forward27 and Bounds29 extra terminal-LF materializations remain qualified; their exact imported objects were not rebuilt.'})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_INDEX_INDEPENDENT_PORT_AND_ACTUAL_SIXTEEN_ROWS','scope':'Existing Root64 Q1 source claim; actual U26=1,U27=9,U28=10 branch, all retained SAME A/P/U and Q/B/C/D hypotheses.','full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','whole_branch_exclusion':False,'self_propagating_induction_frame':False,'global_admission':False,'P196':'UNDECIDED'})
reduction=json.loads((P/'actual/EXACT_ROW_REDUCTION.json').read_text())
save('CORRELATED_ROW_ACCOUNTING.json',{'schema':1,'old_full_pairs':83,'old_U28_ten_pairs':34,'after_Q28_two_exclusion':26,'current_checked_U28_ten_pairs':16,'current_explicit_rows':reduction['surviving_rows'],'other_U28_eleven_or_twelve_pairs_unchanged':49,'combined_necessary_pair_count':65,'qualification':'The compiled theorem is the sixteen-row guarded U28=10 consequence. The combined65 count is DATA bookkeeping with the earlier83-pair theorem, not a separately compiled65-row assertion or a realizability claim.'})
P.joinpath('README.md').write_text('''# Checked zero double-growth port and sixteen actual column29 rows

The index-independent theorem keeps the same growing A→P→U witnesses. Under A_i=10, lowA_(i+1)=1, P_i=0, lowP_(i+1)=0, A_0=9 and positive U_(i+1), it proves the next interior-width bound and three implications: U_(i+1) in1..8 gives U_(i+2)≤U_(i+1)+10; values3..8 give U_(i+2)≥U_(i+1)+1; value9 gives U_(i+2)≥16. It does not claim that its own entry hypotheses propagate automatically.

The second component applies that exact actual-history port at28 and uses all three actual U/T/R carry equations. The U28=10 branch reduces to sixteen correlated column29 rows. The imported audit expands every tuple. This removes nine further pairs after the earlier Q28=2 and ten-to-nine exclusions;65 of the original83 necessary pairs remain across all U28 alternatives. There is no whole-branch exclusion or realizability assertion.

Both components passed their first compilation, official replay and imported literal audit. All six processes used the pinned runtime/Foundation, one CPU,8GiB memory,64MiB stack,60 CPU seconds and60 wall seconds. All imported objects stayed unchanged. No passed stage, original acquisition, decoder, global controller or full-original consumer was executed again.
''')
if P.joinpath('PUBLICATION_TRANSFER_OBSERVATIONS.json').exists():names.append('PUBLICATION_TRANSFER_OBSERVATIONS.json')
names+=['prepare_publication.py','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SOURCE_SCOPE.json','CORRELATED_ROW_ACCOUNTING.json','README.md']
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in names],'binary_files':[{k:v for k,v in b.items() if k!='raw'} for b in bins],'self_omitted':True})
names.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',names)
print(json.dumps({'texts':len(names),'carriers':[{k:v for k,v in x.items() if k!='raw'}for x in bins],'components':[{'component':x['component'],'source':x['source'],'object':x['new_object']}for x in components],'processes':len(stages),'total_seconds':sum(x['seconds'] for x in stages)}))
