from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil
r=Path(__file__).resolve().parent;m='AlternateNineSuccessor'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('OneReentry','/workspace/scratch/uniform-one-reentry-nine-0001','OneReentryNine','9d62c6ad80496741c0c75d7ba6695e35a47e6f76'),
 ('Reentry','/workspace/scratch/uniform-four-reentry-no-exit-0001','FourReentryNoExit','7ea25e8a05410d2ac6f33b9fee8e74c6f883e664'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Transition','/workspace/scratch/uniform-future-nine-two-transition-0001','FutureNineTwoTransition','e56892ca1409b3565e44c6db5622217041fd2e2b'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('P7','/workspace/scratch/uniform-future-nine-seven-transition-0001','FutureNineSevenTransition','ca1af541241461ec3507f18b44ba2c86a787d4ce'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier; no source recompilation or global admission inferred.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Ports.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']],'reused_public_apis':['same_two_or_eleven_next_bound','same_matched_ancestor_transfer','frame_next_support_and_nine_preservation'],'source':v['source'],'audit':v['audit']})
scope='Uniform SAME-witness successor classification for StateFrame9-9-9, lows001/reflected110, with predecessor2/7/11/16. Seven necessary rows are proved. Predecessor2or11 forces the same StateFrame at the next index. The actual upper ancestor mismatch at predecessor16 returns to matched predecessor2/base3 or predecessor7/base8, retaining Q9. For matched predecessor7/base1or6, any non-nine exit instead forces U-next16, P-next9 with zero reflected carry and matched ancestor base9-base, together with exactly the Q14/15/16 exit rows. This is a necessary transition system; retained exits are not asserted realizable or excluded. No full original196 endpoint or global admission follows.'
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[{'path':'failed/attempt1','stage':'compile','returncode':1,'correction':'CARRY_INDEX_CORRECTION.json','kind':'Two explicit definitionally equal carry-index normalizations; all public types and literal audit unchanged.'}],'actual_processes':4,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text()
checker=checker.replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|FourNextRows|NextRows|AlternateNextRows')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('ROW_BRIDGE_REUSE.json');ck('bridge.exact_supplier',d['exact_body'] in raw(d['supplier']).decode());ck('bridge.current_copy',s.count(d['exact_body']),1)
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',''.join(raw(n).decode() for n in assembly['ordered_parts']),s)
 fix=js('CARRY_INDEX_CORRECTION.json');old=raw('failed/attempt1/'+m+'.lean').decode()
 ck('correction.old_source',fp(old.encode())['sha256'],fix['old_source_sha256']);ck('correction.current_source',fp(s.encode())['sha256'],fix['new_source_sha256'])
 ck('correction.old_count',old.count(fix['before']),fix['count']);ck('correction.new_count',s.count(fix['after']),fix['count'])
 ck('correction.forward',old.replace(fix['before'],fix['after']),s);ck('correction.inverse',s.replace(fix['after'],fix['before']),old)
 ck('correction.literal_audit',raw('failed/attempt1/'+m+'Audit.lean'),a.encode())
 for t in x['theorems']:
  name=t['name'];start=old.index('theorem '+name)+len('theorem '+name);header=old[start:old.index(' := by',start)];ck('correction.header.'+name,header,t['compact'])
 fv=js('failed/attempt1/LEAN_VERIFICATION.json');ck('failed.status',fv['status'],'FAILED');ck('failed.one_stage',len(fv['stages']),1);ck('failed.returncode',fv['stages'][0]['returncode'],1)
 ck('failed.log',fp(raw('failed/attempt1/compile.log'))['sha256'],fv['stages'][0]['log_sha256']);ck('failed.native_object','object'not in fv);ck('failed.dependencies',fv['stages'][0]['dependency_objects_unchanged'])
 ck('failed.runtime',fv['runtime'],v['runtime']);ck('failed.limits',fv['limits'],v['limits']);ck('failed.two_observed_errors',raw('failed/attempt1/compile.log').decode().count('error: omega could not prove the goal:'),2)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker)
checker=checker.replace("'actual_processes':3,'failed_compiles':0", "'actual_processes':4,'failed_compiles':1")
(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Actual alternate-nine successor ports\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed after two explicit carry-index normalizations in the last ancestor port. The complete failed source, audit, driver, log and record remain in failed/attempt1, with exact reversible corrections. All24 dependency objects remain unchanged. No historical proof or native pipeline was rerun.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
