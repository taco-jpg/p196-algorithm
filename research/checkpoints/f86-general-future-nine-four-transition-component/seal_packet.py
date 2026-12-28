from pathlib import Path
import ast,base64,gzip,hashlib,json,re,shutil
r=Path(__file__).resolve().parent
m='FutureNineFourTransition'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('Transition','/workspace/scratch/uniform-future-nine-two-transition-0001','FutureNineTwoTransition','e56892ca1409b3565e44c6db5622217041fd2e2b'),
 ('UniformEntry','/workspace/scratch/root64-uniform-nine-entry','UniformNineEntry','15ea64a76d9641bc547817268a071e334e83b16a'),
 ('P7','/workspace/scratch/uniform-future-nine-seven-transition-0001','FutureNineSevenTransition','ca1af541241461ec3507f18b44ba2c86a787d4ce'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier; no source recompilation or global admission inferred.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/P7.lean'}for n in ['row_bit','row_high','row_low','row_ng']],'reused_public_apis':['frame_next_support_and_nine_preservation'],'adaptation':'ROW_BRIDGE_ADAPTATION.json','source':v['source'],'audit':v['audit']})
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':'Uniform actual FourFrame successor: six exact correlated rows; Q-next=9 gives three exact StateFrame alternatives with the same U/T/R/Q/B/C.','rows':[[2,4,9,9,0,0,1],[3,6,14,9,0,1,1],[4,8,17,14,0,0,0],[4,8,17,15,0,0,1],[4,8,18,16,0,1,0],[4,9,9,9,1,0,1]],'row_fields':['U_next','T_next','R_next','Q_next','U_back_after_next','T_back_after_next','R_back_after_next'],'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[],'actual_processes':3,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
c=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('|TwoNextRows)', '|TwoNextRows|StateFrame|FourNextRows)')
needle=" e=js('OBJECT_ENCODING.json');"
insert=""" d=js('ROW_BRIDGE_ADAPTATION.json');old=d['old_prefix'];ck('bridge.old_supplier',old in raw('reference/UniformEntry.lean').decode())
 current=old
 for i,op in enumerate(d['prefix_operations']):
  ck('bridge.forward_count.'+str(i),current.count(op['before']),op['count']);current=current.replace(op['before'],op['after'])
 ck('bridge.actual_full_suffix',s[s.index('theorem same_four_frame_next_rows'):],current+d['new_finish'])
 for i,op in reversed(list(enumerate(d['prefix_operations']))):
  ck('bridge.inverse_count.'+str(i),current.count(op['after']),op['count']);current=current.replace(op['after'],op['before'])
 ck('bridge.full_inverse',current,old)
"""
assert needle in c;c=c.replace(needle,insert+needle);(r/'AUTHOR_DATA_CHECKER.py').write_text(c)
(r/'README.md').write_text('# Uniform actual FourFrame successor\n\nThe exact same U/T/R/Q/B/C witnesses give six correlated successor rows. Under Q-next = 9, the three continuing states are exposed literally by StateFrame; the other rows are Q exits 14, 15, 16. All three strict local stages passed on the first attempt. This checked component does not admit the full original196 endpoint or change the global accepted pool.\n\nAUTHOR_DATA_CHECKER.py is pure structural DATA. The successful Lean stages are preserved; do not rerun them for packet authentication.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
