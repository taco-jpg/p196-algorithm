from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil
r=Path(__file__).resolve().parent;m='TwelveSixPortExclusion'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('Twelve','/workspace/scratch/uniform-twelve-state-exit-0001','TwelveStateExitRestriction','5515c9d36ff3426867326e4e7acf55148c5c5e17'),
 ('Boundary','/workspace/scratch/root64-uniform-one-boundary','UniformOneBoundary','0a5c5084452cc91d94731060c3d1725aa0263a81'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier; no source recompilation or global admission inferred.'})
copies=[{'name':n,'source':'reference/Ports.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']]+[{'name':'six_tail_reflected_zero','source':'reference/Twelve.lean'}]
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':copies,'reused_public_apis':['same_twelve_matched_excludes_fifteen','same_matched_ancestor_transfer','matched_terminal_room'],'source':v['source'],'audit':v['audit']})
scope='Retain the complete checked matched StateFrame12-4-9 conclusion, including Q-next15/16 exclusions and the exact Q-next14/P-next6/base3 exit port, and additionally exclude U-next6. Its same actual predecessor/ancestor port is either P-next4 with matched base1 or P-next13 with the explicit upper carry mismatch. Both supply interior room: the matched case uses the existing terminal-room theorem, and the mismatch would contradict the growing terminal carry at the boundary. The actual following U bound is at most14; the exact earlier tail scalar forces reflected R zero, contradicting the retained row reflected R one. A generic public tail API exposes only the already-derived local premises; the final preserved-telescope theorem derives those premises internally. Remaining Q9 and Q14 alternatives are not asserted realizable or closed.'
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[],'actual_processes':3,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text()
checker=checker.replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|FourNextRows|NextRows|TwelveNextRows')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('INCOMING_SCALAR_ADAPTATION.json');before=d['before'];after=before
 for i,op in enumerate(d['operations']):
  ck('incoming.'+str(i)+'.count',after.count(op['old']),1);after=after.replace(op['old'],op['new'])
 ck('incoming.forward',after,d['after']);ck('incoming.current',after in s);ck('incoming.exact_supplier',before in raw(d['supplier']).decode())
 for op in reversed(d['operations']):after=after.replace(op['new'],op['old'])
 ck('incoming.inverse',after,before)
 d=js('TAIL_BODY_REUSE.json');ck('tail.exact_supplier',d['exact_body']in raw(d['supplier']).decode());ck('tail.current',s.count(d['exact_body']),1)
 d=js('PARENT_TYPE_PRESERVATION.json');prior=raw(d['supplier']).decode();start=prior.index('theorem '+d['parent_theorem'])+len('theorem '+d['parent_theorem']);header=prior[start:prior.index(' := by',start)]
 ck('parent.header',header,d['parent_header']);ck('parent.telescope',d['current_header'].startswith(d['exact_telescope']+' :\\n'))
 expected=d['exact_telescope']+' :\\n    ('+d['entire_parent_conclusion'].strip()+') ∧ '+d['added_conclusion'];ck('parent.full_conclusion',d['current_header'],expected)
 current=next(t for t in x['theorems'] if t['name']=='same_twelve_matched_excludes_six_and_fifteen');ck('parent.actual_current',current['compact'],d['current_header'])
 ck('boundary.no_extra_room','(hi : i < V)'in current['compact'] and '(hi : i + 2 < V)'not in current['compact']);ck('boundary.original_head','(hA0 : A 0 ≤ 9)'in current['compact'])
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',''.join(raw(n).decode() for n in assembly['ordered_parts']),s)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker)
(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Exclusion of the matched twelve-state six port\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed on the first attempt. All26 dependency objects remain unchanged. Five exact row helpers, the exact earlier tail scalar and its whole actual proof suffix are preserved with explicit provenance. No previous proof suite or native pipeline was rerun.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
