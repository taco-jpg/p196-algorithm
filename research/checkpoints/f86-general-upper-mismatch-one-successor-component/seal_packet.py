from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil
r=Path(__file__).resolve().parent;m='UpperMismatchOneSuccessor'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('Upper','/workspace/scratch/uniform-eleven-upper-mismatch-0001','ElevenUpperMismatchTransition','871f24528c77f30c9da1cc7cf1d2877e4738c7c5'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Transition','/workspace/scratch/uniform-future-nine-two-transition-0001','FutureNineTwoTransition','e56892ca1409b3565e44c6db5622217041fd2e2b'),
 ('UniformEntry','/workspace/scratch/root64-uniform-nine-entry','UniformNineEntry','15ea64a76d9641bc547817268a071e334e83b16a'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('P7','/workspace/scratch/uniform-future-nine-seven-transition-0001','FutureNineSevenTransition','ca1af541241461ec3507f18b44ba2c86a787d4ce'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier; no source recompilation or global admission inferred.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Ports.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']],'reused_public_apis':['frame_next_support_and_nine_preservation'],'source':v['source'],'audit':v['audit']})
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':'Uniform residual upper-mismatch U1 successor under the same A/P/U and Q future witnesses: six correlated rows; Q-next9 forces either P2/matchedbase3/StateFrame12-4-9 or P3/matchedbase4/StateFrame13-7-14. The four Q-exit rows remain explicit, without realizability or global exclusion claims.','source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':['failed_attempt1/LEAN_VERIFICATION.json','failed_attempt2/LEAN_VERIFICATION.json'],'actual_processes':5,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
c=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('|TwoNextRows)', '|TwoNextRows|OneNextRows|StateFrame)')
needle=" e=js('OBJECT_ENCODING.json');"
insert=""" d=js('ROW_BRIDGE_ADAPTATION.json');old=d['old_prefix'];ck('bridge.old_exact',old in raw('reference/Four.lean').decode());current=old
 for i,op in enumerate(d['prefix_operations']):
  ck('bridge.forward_count.'+str(i),current.count(op['before']),op['count']);current=current.replace(op['before'],op['after'])
 ck('bridge.insert_count',current.count(d['extra_insert_before']),1);current=current.replace(d['extra_insert_before'],d['extra_insert']+d['extra_insert_before']);ck('bridge.actual_prefix',current,d['new_prefix']);ck('bridge.current_source',current in s)
 ck('bridge.inverse_insert_count',current.count(d['extra_insert']+d['extra_insert_before']),1);current=current.replace(d['extra_insert']+d['extra_insert_before'],d['extra_insert_before'])
 for i,op in reversed(list(enumerate(d['prefix_operations']))):
  ck('bridge.inverse_count.'+str(i),current.count(op['after']),op['count']);current=current.replace(op['after'],op['before'])
 ck('bridge.inverse',current,old)
 d=js('SCALAR_PROOF_CORRECTION.json');failedsource=raw('failed_attempt1/'+m+'.lean').decode();ck('scalar.before_unique',failedsource.count(d['before']),1);ck('scalar.after_unique',s.count(d['after']),1);ck('scalar.whole_inverse',s.replace(js('WIDTH_PROOF_CORRECTION.json')['after'],js('WIDTH_PROOF_CORRECTION.json')['before']).replace(d['after'],d['before']),failedsource);ck('scalar.audit_exact',raw('failed_attempt1/'+m+'Audit.lean'),a.encode());ck('scalar.literal_exact',raw('failed_attempt1/LITERAL_TYPE_EXPANSION.json'),raw('LITERAL_TYPE_EXPANSION.json'))
 fv=js('failed_attempt1/LEAN_VERIFICATION.json');ck('failed.status',fv['status'],'FAILED');ck('failed.count',len(fv['stages']),1);ck('failed.code',fv['stages'][0]['returncode'],-9);ck('failed.timeout',fv['stages'][0]['timed_out']);ck('failed.log_empty',raw('failed_attempt1/compile.log'),b'');ck('failed.source',fp(failedsource.encode()),fv['source']);ck('failed.limits',fv['limits'],v['limits']);ck('failed.no_object','object' not in fv)
 wd=js('WIDTH_PROOF_CORRECTION.json');middle=raw('failed_attempt2/'+m+'.lean').decode();ck('width.before_unique',middle.count(wd['before']),1);ck('width.after_unique',s.count(wd['after']),1);ck('width.inverse',s.replace(wd['after'],wd['before']),middle);ck('width.audit_exact',raw('failed_attempt2/'+m+'Audit.lean'),a.encode());ck('width.literal_exact',raw('failed_attempt2/LITERAL_TYPE_EXPANSION.json'),raw('LITERAL_TYPE_EXPANSION.json'))
 wv=js('failed_attempt2/LEAN_VERIFICATION.json');ck('failed2.count',len(wv['stages']),1);ck('failed2.code',wv['stages'][0]['returncode'],1);ck('failed2.source',fp(middle.encode()),wv['source']);ck('failed2.log',fp(raw('failed_attempt2/compile.log'))['sha256'],wv['stages'][0]['log_sha256']);ck('failed2.limits',wv['limits'],v['limits']);ck('failed2.no_object','object' not in wv)
"""
assert needle in c;c=c.replace(needle,insert+needle).replace("'actual_processes':3,'failed_compiles':0","'actual_processes':5,'failed_compiles':2");(r/'AUTHOR_DATA_CHECKER.py').write_text(c)
(r/'README.md').write_text('# Uniform residual upper-mismatch successor\n\nThe explicit U1/T4/R9 state from the upper mismatch has six necessary successor rows. All witnesses remain the same. If the next Q is9, the actual growing A/P equations force a return to matched ancestor base3 with P2 and U12/T4/R9, or matched base4 with P3 and U13/T7/R14. The remaining four rows are Q exits14/15/16. No retained row is asserted realizable, and no global exclusion or pool admission is claimed.\n\nTwo failed compiles are preserved: the60-second empty-log timeout and the later concrete width argument error. The finite scalar tactic change and derived width proof leave every source header, expanded literal audit and all resource limits unchanged. The current strict stage records and exact whole suppliers are preserved. The author checker is pure DATA.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
