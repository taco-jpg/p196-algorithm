from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil
r=Path(__file__).resolve().parent;m='TwelveStateExitRestriction'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('Boundary','/workspace/scratch/root64-uniform-one-boundary','UniformOneBoundary','0a5c5084452cc91d94731060c3d1725aa0263a81'),
 ('UpperOne','/workspace/scratch/uniform-upper-one-successor-0001','UpperMismatchOneSuccessor','5378cfa3c08d1027934c89ccb0f7fff143c11b24'),
 ('Reentry','/workspace/scratch/uniform-four-reentry-no-exit-0001','FourReentryNoExit','7ea25e8a05410d2ac6f33b9fee8e74c6f883e664'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Transition','/workspace/scratch/uniform-future-nine-two-transition-0001','FutureNineTwoTransition','e56892ca1409b3565e44c6db5622217041fd2e2b'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('P7','/workspace/scratch/uniform-future-nine-seven-transition-0001','FutureNineSevenTransition','ca1af541241461ec3507f18b44ba2c86a787d4ce'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier; no source recompilation or global admission inferred.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Ports.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']],'reused_public_apis':['same_matched_ancestor_transfer','frame_next_support_and_nine_preservation','matched_terminal_room'],'source':v['source'],'audit':v['audit']})
scope='Uniform SAME-witness restriction for StateFrame12-4-9, lows000/reflected011. The actual future gives six necessary rows. With predecessor2 and matched ancestor base3, the U-next8 port forces P-next6 and matched base3, with zero low and reflected predecessor carries. A new actual six-predecessor tail lemma forces the relevant reflected R carry to zero, excluding Q-next15; Q-next16 is absent from the six-row support. Thus every non-nine exit is Q-next14 with the exact P-next6/base3 port. The existing matched_terminal_room API derives both required interior steps from i<V, the original A0 bound and growth, so the final result has no separate extra room premise. Q-next14 and remaining Q9 ports stay open; no realizability or complete original196 closure is claimed.'
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[],'actual_processes':3,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text()
checker=checker.replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|FourNextRows|NextRows|TwelveNextRows')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('ROW_BRIDGE_ADAPTATION.json');old=d['old_prefix'];new=old
 for i,op in enumerate(d['operations']):
  ck('bridge.'+str(i)+'.count',new.count(op['old']),1);new=new.replace(op['old'],op['new'])
 ck('bridge.forward',new,d['new_prefix']);ck('bridge.in_source',new in s)
 for op in reversed(d['operations']):new=new.replace(op['new'],op['old'])
 ck('bridge.inverse',new,old);ck('bridge.exact_supplier',old in raw(d['supplier']).decode())
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',''.join(raw(n).decode() for n in assembly['ordered_parts']),s)
 last=next(t for t in x['theorems'] if t['name']=='same_twelve_matched_excludes_fifteen')
 ck('boundary.no_extra_room','(hi : i < V)'in last['compact'] and '(hi : i + 1 < V)'not in last['compact'] and '(hi : i + 2 < V)'not in last['compact'])
 ck('boundary.same_original_head','(hA0 : A 0 ≤ 9)'in last['compact']);ck('boundary.actual_two_uses',s.count('matched_terminal_room A V'),2)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker)
(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Matched twelve-state exit restriction\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed on the first attempt. All25 dependency objects remain unchanged. The new tail scalar and actual predecessor/future joins are checked together; no prior theorem or native pipeline was rerun.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
