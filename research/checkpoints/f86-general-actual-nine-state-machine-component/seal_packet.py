from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil
r=Path(__file__).resolve().parent;m='ActualNineStateMachine'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('FirstExit','/workspace/scratch/uniform-future-nine-first-exit-0001','FutureNineFirstExit','949ba8ab6cfa1e1c3088eaaa96d406e64842ea04'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Transition','/workspace/scratch/uniform-future-nine-two-transition-0001','FutureNineTwoTransition','e56892ca1409b3565e44c6db5622217041fd2e2b'),
 ('UniformEntry','/workspace/scratch/root64-uniform-nine-entry','UniformNineEntry','15ea64a76d9641bc547817268a071e334e83b16a'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('P7','/workspace/scratch/uniform-future-nine-seven-transition-0001','FutureNineSevenTransition','ca1af541241461ec3507f18b44ba2c86a787d4ce'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier; no source recompilation or global admission inferred.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Ports.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']],'reused_public_apis':['frame_next_support_and_nine_preservation','frame_interval_or_first_exit','actual_frame_has_first_exit'],'source':v['source'],'audit':v['audit']})
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':'Uniform numeric transition interface for the same actual A/P/U and Q/B/C witnesses. Five column values and ten carry bits are bounded, all fifteen scalar successor equations are derived, and Q-next9 preserves the actual future Frame. The actual first exit has a complete Frame trace and numeric machine steps at every ancestor-interior index k+1<V. The final boundary suffix is explicit; no scalar reachability certificate, realizability, branch closure or global admission is claimed.','source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':['failed_attempt1/LEAN_VERIFICATION.json'],'actual_processes':4,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text()
checker=checker.replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|FourNextRows|NextRows')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('RESERVED_IDENTIFIER_CORRECTION.json');old=raw('failed_attempt1/'+m+'.lean').decode();new=old
 for i,op in enumerate(d['operations']):
  ck('identifier.'+str(i)+'.count',new.count(op['old']),1);new=new.replace(op['old'],op['new'])
 ck('identifier.forward',new,s)
 for op in reversed(d['operations']):new=new.replace(op['new'],op['old'])
 ck('identifier.inverse',new,old);ck('identifier.audit_unchanged',raw('failed_attempt1/'+m+'Audit.lean'),raw(m+'Audit.lean'))
 fv=js('failed_attempt1/LEAN_VERIFICATION.json');ck('failure.status',fv['status'],'FAILED');ck('failure.stages',len(fv['stages']),1);ck('failure.code',fv['stages'][0]['returncode'],1);ck('failure.no_object','object' not in fv);ck('failure.limits',fv['limits'],v['limits'])
 ck('failure.source',fp(old.encode()),fv['source']);ck('failure.audit',fp(raw('failed_attempt1/'+m+'Audit.lean')),fv['audit']);ck('failure.log',fp(raw('failed_attempt1/compile.log'))['sha256'],fv['stages'][0]['log_sha256']);ck('failure.actual_diagnostic',"unexpected token 'prefix'" in raw('failed_attempt1/compile.log').decode())
 ck('numeric_fifteen_equations',len(x['definitions']['NumericStep']['body'].split('∧')),15)
 ck('state_five_columns_ten_bits',len(x['definitions']['StateBound']['body'].split('∧')),15)
 ck('actual_trace_interior_is_explicit','k + 1 < V' in x['theorems'][-1]['compact'])
"""
checker=checker.replace("'actual_processes':3,'failed_compiles':0", "'actual_processes':4,'failed_compiles':1")
checker=checker.replace('StateFrame|FourNextRows|NextRows','StateFrame|FourNextRows|NextRows|ObservedStep|ObservedValid|ObservedBound|NumericStep|StateValid|StateBound')
assert marker in checker;checker=checker.replace(marker,extra+marker)
(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Uniform actual-history numeric machine interface\n\nAll three public theorems retain the same A/P/U and actual Q/B/C witnesses. The interface derives the five bounded column values, ten carry bits, and all fifteen successor equations. An actual first Q exit exists; every earlier Q position retains Frame, and every ancestor-interior position has the exact numeric transition. The possible final boundary suffix is explicitly outside the ancestor-interior step condition. This is a necessary finite-state interface, not a reachability proof, realizability claim, or global branch closure.\n\nOne failed parser attempt used a reserved local identifier. Its full source, audit and diagnostic are preserved; the two-token correction changes no public type, audit, proof premise, or limit. The corrected component passed compile, official replay and fully expanded literal audit. No dependency source was recompiled.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
