from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil
r=Path(__file__).resolve().parent;m='FourteenExitObstruction'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('Reentry','/workspace/scratch/uniform-four-reentry-no-exit-0001','FourReentryNoExit','7ea25e8a05410d2ac6f33b9fee8e74c6f883e664'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Transition','/workspace/scratch/uniform-future-nine-two-transition-0001','FutureNineTwoTransition','e56892ca1409b3565e44c6db5622217041fd2e2b'),
 ('UniformEntry','/workspace/scratch/root64-uniform-nine-entry','UniformNineEntry','15ea64a76d9641bc547817268a071e334e83b16a'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('P7','/workspace/scratch/uniform-future-nine-seven-transition-0001','FutureNineSevenTransition','ca1af541241461ec3507f18b44ba2c86a787d4ce'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier; no source recompilation or global admission inferred.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Ports.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']],'reused_public_apis':['same_matched_ancestor_transfer','same_four_frame_next_rows','same_two_or_eleven_next_bound'],'source':v['source'],'audit':v['audit']})
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':'Uniform same-witness obstruction for one FourFrame exit family. Matched ancestor base2..8 with current P2 forces next U at least3; the low4-8 exit row with three zero reflected cuts forces it at most2. Consequently current FourFrame with P2 and matched ancestor base0 cannot have next Q14. Width assumptions are explicit and no retained alternative is claimed realizable; Q15/16 and other states remain open.','source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':['failed/attempt1/LEAN_VERIFICATION.json'],'actual_processes':4,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text()
checker=checker.replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|FourNextRows|NextRows|LowFourExitRow')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('LOCAL_ZERO_NORMALIZATION_CORRECTION.json');old=raw('failed/attempt1/'+m+'.lean').decode()
 ck('correction.unique_forward',old.count(d['old']),1);ck('correction.forward',old.replace(d['old'],d['new']),s);ck('correction.unique_inverse',s.count(d['new']),1);ck('correction.inverse',s.replace(d['new'],d['old']),old)
 ck('correction.before_binding',fp(old.encode()),d['source_before']);ck('correction.after_binding',fp(s.encode()),d['source_after']);ck('correction.literal_audit',raw('failed/attempt1/'+m+'Audit.lean'),raw(m+'Audit.lean'))
 for t in x['theorems']:
  at=old.index('theorem '+t['name'])+len('theorem '+t['name']);ck('correction.header.'+t['name'],old[at:old.index(' := by',at)],t['compact'])
 fv=js('failed/attempt1/LEAN_VERIFICATION.json');ck('failure.status',fv['status'],'FAILED');ck('failure.stages',len(fv['stages']),1);ck('failure.code',fv['stages'][0]['returncode'],1);ck('failure.no_object','object' not in fv);ck('failure.limits',fv['limits'],v['limits'])
 ck('failure.source',fp(old.encode()),fv['source']);ck('failure.audit',fp(raw('failed/attempt1/'+m+'Audit.lean')),fv['audit']);ck('failure.log',fp(raw('failed/attempt1/compile.log'))['sha256'],fv['stages'][0]['log_sha256']);ck('failure.actual_diagnostic',"did not find instance of the pattern" in raw('failed/attempt1/compile.log').decode())
 ck('scope.unresolved_exits','Q15/16' in js('RESULT_AND_SCOPE.json')['scope']);ck('processes',js('RESULT_AND_SCOPE.json')['actual_processes'],4)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker).replace("'actual_processes':3,'failed_compiles':0","'actual_processes':4,'failed_compiles':1")
(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Uniform FourFrame exit obstruction\n\nThe same actual A/P/U witnesses yield a reusable lower bound: matched ancestor base2..8 with current P2 forces next U at least3. A low4-8 row with low carries0/1 and three zero reflected cuts instead forces next U at most2. These facts exclude the Q-next14 port for current FourFrame with P2 and matched ancestor base0. Every ancestor-interior width condition is explicit. Other exit values and states remain unresolved. No global closure, realizability or admission is claimed.\n\nOne actual failed compile retained an explicit +0 beneath modulo. Its complete source, audit, diagnostic and exact correction are preserved. The corrected component passed strict compile, official replay and fully expanded literal audit. No supplier was recompiled.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
