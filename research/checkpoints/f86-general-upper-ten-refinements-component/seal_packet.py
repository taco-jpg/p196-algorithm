from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil,re
r=Path(__file__).resolve().parent;m='UpperTenRefinements'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [('Parent','/home/agent/uniform-upper-ten-successor-0001','UpperTenSuccessor','dab425a712bf36f116565885080d393c16519dd3'),('Rows','/workspace/scratch/root64-normal-one-fourteen-wrap-filter-0001','NormalOneFourteenWrapFilter','1d5b1412556086062e6830687863f54a0b96b067')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,nm in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/nm)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'expected_status':json.loads((d/'LEAN_VERIFICATION.json').read_text())['status'],'qualification':'Exact checked supplier reused without recompilation, historical-suite repetition or global admission.'})
shutil.copyfile('/home/agent/uniform-upper-ten-successor-0001/PUBLIC_INTERFACES.json',r/'reference/Parent_PUBLIC_INTERFACES.json')
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Parent.lean'}for n in ['row_bit','row_high']]+[{'name':'row_ng','source':'reference/Rows.lean'}],'reused_public_apis':['same_u26_nine_one_fourteen_upper_ten_successor'],'source':v['source'],'audit':v['audit'],'qualified_row_low_copy':{'source':'reference/Parent.lean','qualification':'Exact row_low declaration body; an open command follows it in the current source before row_ng.'},'parent_preservation':'PARENT_CONCLUSION_PRESERVATION.json','public_interfaces':'PUBLIC_INTERFACES.json','parent_independent_review':'bf2bddda7ef8a5dc35f7124c003320fa3d59e41f','parent_review_readback':'ff74bbae5d758a2d3e90ead510bdbf05713dfa7c','root_authentication':'ROOT_GENUINE_PARENT_JOIN121.json','source_role':'Root-assigned bounded UpperTen refinement. The Q9 continuation is paused separately; no duplicate full Refined/native integration.'})
scope=(r/'SCOPE.txt').read_text().strip()
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[{'path':'history/attempt'+str(j)+'/LEAN_VERIFICATION.json','status':'FAILED','reason':'Strict60-second timeout with empty log'if j<6 else 'Explicit recursion-depth error in the private high-profile simplifier; failed sorryAx output not accepted.'}for j in range(1,7)],'actual_processes':9,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|FourteenNextValues|FourteenAncestorRows|FourteenFilteredRows|FourteenWrapRows|HighExitBad|UpperFiveRows|UpperFiveHighProfiles')
checker=checker.replace("ck(ref['label']+'.status',sv['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')","ck(ref['label']+'.status',sv['status'],ref['expected_status'])")

checker=checker.replace("'actual_processes':3,'failed_compiles':0","'actual_processes':9,'failed_compiles':6")
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=(r/'AUTHOR_DATA_EXTRA.py.txt').read_text()
assert marker in checker;checker=checker.replace(marker,extra+marker);(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Upper-ten SAME-history refinement\n\n'+scope+'\n\nCurrent strict compile, official replay 和 fully expanded literal audit passed. Five strict60-second timeouts and one recursion-depth compiler failure are preserved. The exact whole inverse, private context isolation, explicit carry proof, and temporary diagnostics are recorded. All31 exact dependency objects are reused unchanged; no previous successful proof is recompiled. No global pool admission or complete branch closure is claimed.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
