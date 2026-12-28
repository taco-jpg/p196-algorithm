from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil,re
r=Path(__file__).resolve().parent;m='SeventeenEightMatchedTransition'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [('Previous','/home/agent/uniform-sixteen-nine-matched-exit-0001','SixteenNineMatchedExitRestriction','429345cada2e6511d47df41ff7cc7f913a762e32'),('Phase','/home/agent/uniform-ancestor-phase-closure-0001','ActualAncestorPhaseClosure','3050836f8f7bfec237a2327badfe0d069a08c2d4'),('Boundary','/workspace/scratch/root64-uniform-one-boundary','UniformOneBoundary','0a5c5084452cc91d94731060c3d1725aa0263a81'),('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61'),('HighExit','/workspace/scratch/root64-frame-high-exit-next-0001','FrameHighExitNext','c887abd432f3cd3122be05236364374c849d5e19')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'expected_status':json.loads((d/'LEAN_VERIFICATION.json').read_text())['status'],'qualification':'Exact checked supplier reused without recompilation or global admission; original receipt schema remains unchanged.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Previous.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']],'reused_public_apis':['same_matched_ancestor_phase_step','matched_terminal_room','frame_next_support_and_nine_preservation'],'source':v['source'],'audit':v['audit'],'qualified_future_adapter':'FUTURE_PROOF_ADAPTATION.json','source_correction':'QUOTIENT_NORMALIZATION_CORRECTION.json'})
scope=(r/'SCOPE.txt').read_text().strip()
failed=json.loads((r/'history/attempt1/LEAN_VERIFICATION.json').read_text())
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[{'path':'history/attempt1/LEAN_VERIFICATION.json','status':failed['status'],'stages':failed['stages'],'qualification':'Incoming quotient-balance failure; failed sorryAx is not accepted. The extra Q14 exclusion is a separate appended public result.'}],'actual_processes':4,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|SeventeenEightNextRows')
checker=checker.replace("ck(ref['label']+'.status',sv['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')","ck(ref['label']+'.status',sv['status'],ref['expected_status'])")
checker=checker.replace("'actual_processes':3,'failed_compiles':0","'actual_processes':4,'failed_compiles':1")
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=(r/'AUTHOR_DATA_EXTRA.py.txt').read_text()
assert marker in checker;checker=checker.replace(marker,extra+marker);(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Uniform seventeen-state matched-six transition\n\n'+scope+'\n\nCurrent strict compile, official replay 和 fully expanded literal audit passed. All40 dependency objects remain unchanged. The first quotient-balance failure 和 its exact correction are preserved; the Q14 strengthening is a separate appended theorem. No full actual196 endpoint or global pool admission is claimed.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
