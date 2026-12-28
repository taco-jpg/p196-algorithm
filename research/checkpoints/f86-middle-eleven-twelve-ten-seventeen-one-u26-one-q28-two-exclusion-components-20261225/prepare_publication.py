import ast,gzip,hashlib,json,pathlib,re,shutil
P=pathlib.Path(__file__).resolve().parent
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[('scalar','SeventeenOneU26OneQ28TwoScalar30','/workspace/scratch/audit-seventeen-one-u26-one-q28-two-scalar30-0001','LEAN_VERIFICATION_COMPLETE.json'),('future','SeventeenOneU26OneQ28TwoFuture30','/workspace/scratch/audit-seventeen-one-u26-one-q28-two-future30-0001','LEAN_VERIFICATION.json'),('future_upper','SeventeenOneU26OneQ28TwoFutureUpper30','/workspace/scratch/audit-seventeen-one-u26-one-q28-two-future-upper30-0001','LEAN_VERIFICATION.json'),('actual','SeventeenOneU26OneQ28TwoExclusion','/workspace/scratch/audit-seventeen-one-u26-one-q28-two-exclusion-0001','LEAN_VERIFICATION.json')]
names=[];bins=[];components=[];allstages=[];types={};deps={}
for key,module,directory,reportname in items:
 d=pathlib.Path(directory);out=P/key;out.mkdir(exist_ok=True);r=json.loads((d/reportname).read_text());s=(d/(module+'.lean')).read_text();a=(d/(module+'Audit.lean')).read_text()
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a)
 assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
 raw=(d/(module+'.olean')).read_bytes();assert fp(raw)==r['object'];z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
 carrier=key+'/'+module+'.olean.gz';P.joinpath(carrier).write_bytes(z);bins.append({'path':carrier,**fp(z),'raw':fp(raw)})
 local=[module+'.lean',module+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']
 if key=='scalar':local+=['LEAN_VERIFICATION_COMPLETE.json','FINALIZE_REPORT_DATA_ONLY.py','WRAPPER_POSTCHECK_RECOVERY.json']
 if (d/'SOURCE_REPAIR_DELTA.json').exists():local+=['SOURCE_REPAIR_DELTA.json']
 if (d/'append_full_source.py').exists():local+=['append_full_source.py']
 if (d/'repair_reflected_cases.py').exists():local+=['repair_reflected_cases.py']
 failed=[]
 for f in sorted(d.glob('failed_attempt*')):
  q=json.loads((f/'LEAN_VERIFICATION.json').read_text());assert q['status']=='FAILED'
  assert (f/(module+'Audit.lean')).read_bytes()==a.encode()
  for p in sorted(f.iterdir()):
   if p.is_file():local.append(str(p.relative_to(d)))
  failed.append({'directory':str(f.relative_to(d)),'source':fp((f/(module+'.lean')).read_bytes()),'stages':q['stages']})
  allstages += [dict(x,component=key,attempt=str(f.relative_to(d))) for x in q['stages']]
 allstages += [dict(x,component=key,attempt='successful') for x in r['stages']]
 for n in local:
  target=out/n;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(d/n,target);names.append(key+'/'+n)
 components.append({'component':key,'module':module,'source':{'path':key+'/'+module+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+module+'Audit.lean',**fp(a)},'new_object':fp(raw),'carrier':carrier,'stages':r['stages'],'axioms':r['axioms'],'limits':r['limits'],'failed_compile_attempts':failed,'postcheck_recovery':r.get('postcheck_recovery'),'full_original_endpoint_compiled':False})
 tt={}
 for m in re.finditer(r'^theorem (\w+)',s,re.M):tt[m.group(1)]=s[m.start():s.index(' := by',m.start())]
 types[key]={'complete_public_headers':tt,'audit':fp(a)}
 runner=(d/'verify_three_stages.py').read_text();j=runner.index('dependency_objects = ')+len('dependency_objects = ')
 deps[key]=ast.literal_eval(runner[j:runner.index('\n',j)])
 for node in ast.parse(runner).body:
  if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Subscript) and isinstance(node.targets[0].value,ast.Name) and node.targets[0].value.id=='dependency_objects':
   deps[key][ast.literal_eval(node.targets[0].slice)]=ast.literal_eval(node.value)
 assert all(fp(pathlib.Path(q).read_bytes())['sha256']==v for q,v in deps[key].items())
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'ALL_FOUR_COMPONENTS_COMPILE_REPLAY_IMPORTED_AUDIT_PASS','components':components,'successful_stage_repetitions':0,'original_provider_calls':0,'global_native_gate_calls':0})
save('PUBLIC_TYPES.json',{'schema':1,'components':types,'scalar_audit_qualification':'The AP port exact-type audit references four complete local arithmetic definitions; their exact source definitions and eight individual axiom reports are retained. The actual-history theorem and both future impossibility types contain no such local AP aliases.'})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(allstages),'stages':allstages,'total_seconds':sum(x['seconds'] for x in allstages),'successful_stage_repetitions':0,'scalar_wrapper_postcheck_failed_after_three_successful_processes':True,'postcheck_recovery_data_only':True,'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_checked_pre_and_post_stages':True,'immediate_actual_parent':{'commit':'6bbaa5b6ae36b2fa453bcb0a754fdbe9aec76d34','readback':'f8cf1c3ac4a6933a8bb32760e86b7c189c045bc2'},'correlated_pairs':{'commit':'a941bc2d41294f4decc354ebcad6eea37747bd92','readback':'b5b9464df82d1acdbd9e929b981931546be8b9fd'},'historical_local_extra_LF_qualification':'Forward27 and Bounds29 source copies have the already-recorded extra terminal LF; imported object identities remain exact and their source was not recompiled.'})
tab=json.loads(pathlib.Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001/EXACT_CORRELATED_PAIRS.json').read_text())
q2=[x for x in tab['pairs'] if x['column28'][3]==2];both=[x for x in tab['pairs'] if x['column28'][3]==2 or (x['column28'][0]==10 and x['column29'][0]==9)]
assert len(q2)==8 and len(both)==9
save('EXCLUDED_ROWS.json',{'schema':1,'current_consequence':'Q28≠2 under the complete retained SAME U26=1,U27=9 history.','excluded_column28_row':[10,0,0,2,0,0,1],'current_excluded_pairs':q2,'combined_with_prior_ten_nine_exclusion_count':len(both),'arithmetic_remaining_pair_count':83-len(both),'arithmetic_remaining_column28_count':7,'qualification':'Counts are exact DATA consequences of the two checked exclusions and the earlier checked83-pair theorem. No realizability or separately compiled74-row statement is asserted.'})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_ISOLATED_SAME_HISTORY_Q28_TWO_EXCLUSION','scope':'Existing Root64 Q1 source claim; U26=1,U27=9 branch, all retained SAME actual A/P/U and Q/B/C/D hypotheses.','full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','whole_branch_exclusion':False,'uniform_induction':False,'new_public_premises_in_full_conditional_theorem':0,'global_admission':False,'P196':'UNDECIDED'})
P.joinpath('README.md').write_text('''# Checked exclusion of Q28=2 in the SAME U26=1,U27=9 branch

Four isolated components provide a bounded scalar A/P transition, two actual future-history obstructions, a further actual future upper bound, and their full SAME-history composition. The final theorem keeps the complete earlier telescope and proves Q28≠2. Eight of the earlier83 pairs have Q28=2. Together with the separate ten-to-nine exclusion, nine distinct pairs are removed and seven column28 rows remain. This does not assert realizability or whole-branch closure.

The scalar component completed all three native stages, after which its wrapper incorrectly counted only axiom-dependent reports and missed valid no-axioms lines. The complete original report and wrapper are preserved; DATA-only exact endpoint parsing completed the receipt without repeating any stage. Each future component retains its failed first compile and explicit normalization repair. The actual component retains both failed private selectors, including the two reflected-R-one cases omitted in the original private disjunction. The repaired private selector includes those cases, a stronger actual A/P lower port, and the checked future upper bound. Both public statements and the full imported audit remain unchanged across the failed composition attempts. All successful objects and passed stages remain unchanged.

Every actual process used the same pinned runtime and Foundation, one CPU,8GiB memory,64MiB stack,60 CPU seconds and60 wall seconds. No original provider, decoder, global controller, global success verifier, or full-original consumer compilation was invoked.
''')
meta=['prepare_publication.py','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','EXCLUDED_ROWS.json','SOURCE_SCOPE.json','README.md'];names+=meta
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in names],'binary_files':[{k:v for k,v in b.items() if k!='raw'} for b in bins],'self_omitted':True});names.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',names)
print(json.dumps({'texts':len(names),'binary_carriers':len(bins),'components':[{'component':x['component'],'source':x['source'],'object':x['new_object']} for x in components],'processes':len(allstages),'total_seconds':sum(x['seconds'] for x in allstages)}))
