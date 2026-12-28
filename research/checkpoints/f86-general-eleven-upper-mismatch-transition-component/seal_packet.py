from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil
r=Path(__file__).resolve().parent;m='ElevenUpperMismatchTransition'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('Obstruction','/workspace/scratch/uniform-future-nine-two-obstruction-0001','FutureNineTwoObstruction','e56892ca1409b3565e44c6db5622217041fd2e2b'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Transition','/workspace/scratch/uniform-future-nine-two-transition-0001','FutureNineTwoTransition','e56892ca1409b3565e44c6db5622217041fd2e2b'),
 ('UniformEntry','/workspace/scratch/root64-uniform-nine-entry','UniformNineEntry','15ea64a76d9641bc547817268a071e334e83b16a'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('P7','/workspace/scratch/uniform-future-nine-seven-transition-0001','FutureNineSevenTransition','ca1af541241461ec3507f18b44ba2c86a787d4ce'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier; no source recompilation or global admission inferred.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Obstruction.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow','small_all_high_row_impossible']],'reused_public_apis':['same_run_frame_next_rows','frame_next_support_and_nine_preservation','zero_predecessor_two_row_impossible'],'source':v['source'],'audit':v['audit']})
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':'Uniform upper carry-mismatch P11 ports: actual Ai9/lowA_next0/highA_next1 retain the seven exact rows and exclude U-next2 by the same future witnesses. U-next4 returns P2/matchedbase3/FourFrame; U-next9 returns P7/matchedbase8/RunFrame. The U-next1 boundary remains explicit with A-next9/P-next9 and exact low/high cuts.','source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':['failed_attempt1/LEAN_VERIFICATION.json'],'actual_processes':4,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
c=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('|TwoNextRows)', '|TwoNextRows|UpperPorts|NextRows)')
needle=" e=js('OBJECT_ENCODING.json');"
insert=""" d=js('NINE_OBSTRUCTION_ADAPTATION.json');ck('obstruction.old_exact',decls(raw('reference/Obstruction.lean').decode())['zero_predecessor_two_row_impossible'].split('\\n#print')[0].rstrip(),d['old_complete_declaration']);ck('obstruction.current_exact',decls(s)['nine_predecessor_two_row_impossible'],d['new_complete_declaration'])
 ck('obstruction.future_suffix',d['old_complete_declaration'][d['old_complete_declaration'].index('  have ulNext :'):],d['new_complete_declaration'][d['new_complete_declaration'].index('  have ulNext :'):])
 d=js('SCALAR_PROOF_CORRECTION.json');old=raw('failed_attempt1/'+m+'.lean').decode();ck('scalar.unique_before',old.count(d['before']),1);ck('scalar.unique_after',s.count(d['after']),1);ck('scalar.inverse',s.replace(d['after'],d['before']),old)
 ck('scalar.audit_preserved',raw('failed_attempt1/'+m+'Audit.lean'),a.encode());ck('scalar.type_preserved',raw('failed_attempt1/LITERAL_TYPE_EXPANSION.json'),raw('LITERAL_TYPE_EXPANSION.json'))
 fv=js('failed_attempt1/LEAN_VERIFICATION.json');ck('failed.actual_code',fv['stages'][0]['returncode'],1);ck('failed.actual_stage_count',len(fv['stages']),1);ck('failed.limits',fv['limits'],v['limits']);ck('failed.source',fp(old.encode()),fv['source']);ck('failed.log',fp(raw('failed_attempt1/compile.log'))['sha256'],fv['stages'][0]['log_sha256']);ck('failed.no_object','object' not in fv)
"""
assert needle in c;c=c.replace(needle,insert+needle).replace("'actual_processes':3,'failed_compiles':0", "'actual_processes':4,'failed_compiles':1");(r/'AUTHOR_DATA_CHECKER.py').write_text(c)
(r/'README.md').write_text('# Uniform P11 upper carry mismatch\n\nThis checked actual-witness theorem preserves all seven RunFrame successor rows and explicitly excludes U-next2. The zero predecessor alternative uses the existing public obstruction; the P9 alternative supplies the same future contradiction from its exact two P cuts. The U-next4 and U-next9 branches return matched bases3 and8. U-next1 remains an explicit necessary boundary state, not an exclusion or realizability claim.\n\nOne failed finite simp_all proof and all diagnostics are retained. A unique tactic change to unfold plus omega passed compile, official replay and the unchanged expanded literal audit; all strict limits are unchanged. Four actual processes total. No global pool admission.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
