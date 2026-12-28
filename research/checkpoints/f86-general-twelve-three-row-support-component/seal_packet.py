from pathlib import Path
import ast,base64,gzip,hashlib,json,re,shutil
r=Path(__file__).resolve().parent;m='TwelveThreeRowSupport'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def decls(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s));return {m.group(1):s[m.start():ms[i+1].start()if i+1<len(ms)else len(s)].rstrip()for i,m in enumerate(ms)}
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('SixPort','/workspace/scratch/uniform-twelve-six-exclusion-0001','TwelveSixPortExclusion','298ef7e4d67080779c38952657c2a4ff181a295e'),
 ('Twelve','/workspace/scratch/uniform-twelve-state-exit-0001','TwelveStateExitRestriction','5515c9d36ff3426867326e4e7acf55148c5c5e17'),
 ('Boundary','/workspace/scratch/root64-uniform-one-boundary','UniformOneBoundary','0a5c5084452cc91d94731060c3d1725aa0263a81'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier reused without recompilation or global admission.'})
source=(r/(m+'.lean')).read_text();prior=(r/'reference/Twelve.lean').read_text();ds,dp=decls(source),decls(prior)
write('WHOLE_PROOF_ADAPTATIONS.json',{'schema':1,'supplier':'reference/Twelve.lean','operations':[{'prior_name':'three_base_excludes_fifteen','current_name':'base_three_excludes_sixteen','before':dp['three_base_excludes_fifteen'],'after':ds['base_three_excludes_sixteen'],'scope':'Private normal/mismatch balance proof, with p15 replaced by p16 and the declaration name changed.'},{'prior_name':'same_two_base_three_eight_port','current_name':'same_two_base_three_nine_port','before':dp['same_two_base_three_eight_port'],'after':ds['same_two_base_three_nine_port'],'scope':'Actual same-witness incoming proof adapted from U-next8/P-next6 to U-next9/P-next7; exact changed scalar suppliers and resulting matched base4 are explicit.'}]})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Twelve.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']],'reused_public_apis':['same_twelve_matched_excludes_six_and_fifteen','same_twelve_state_next_rows','same_two_base_three_eight_port','same_matched_ancestor_transfer','matched_terminal_room'],'source':v['source'],'audit':v['audit'],'qualified_adaptations':['INCOMING_SCALAR_ADAPTATION.json','WHOLE_PROOF_ADAPTATIONS.json']})
scope='Retain the entire matched Twelve-state six/fifteen exclusion and reduce its six original necessary rows to three: (U,T,R,Q,backs)=(4,9,9,9,0,1,1),(8,18,17,14,1,1,0),(9,9,9,9,0,1,1). The excluded U-next8/Q-next9 row forces the SAME P-next6 and matched ancestor base3, hence interior room and next incoming U>=6; its two zero reflected cuts force the opposite upper bound. The U-next9 survivor forces P-next7, zero low/reflected P carries and matched ancestor base4. Q-next9 preserves the actual Frame and yields the two exact StateFrame continuations. No additional width or realizability premise, and no complete branch closure.'
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[],'actual_processes':3,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|NextRows|TwelveNextRows|TwelveThreeRows')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('INCOMING_SCALAR_ADAPTATION.json');before=d['before'];after=before
 for i,op in enumerate(d['operations']):
  ck('incoming.'+str(i)+'.count',after.count(op['old']),1);after=after.replace(op['old'],op['new'])
 ck('incoming.forward',after,d['after']);ck('incoming.current',after in s);ck('incoming.exact_supplier',before in raw(d['supplier']).decode())
 for op in reversed(d['operations']):after=after.replace(op['new'],op['old'])
 ck('incoming.inverse',after,before)
 d=js('WHOLE_PROOF_ADAPTATIONS.json');prior=raw(d['supplier']).decode()
 for op in d['operations']:
  ck(op['current_name']+'.whole_before',decls(prior)[op['prior_name']],op['before']);ck(op['current_name']+'.whole_after',decls(s)[op['current_name']],op['after'])
  ck(op['current_name']+'.forward',op['before'].replace(op['before'],op['after']),op['after']);ck(op['current_name']+'.inverse',op['after'].replace(op['after'],op['before']),op['before'])
 d=js('PARENT_TYPE_PRESERVATION.json');prior=raw(d['supplier']).decode();start=prior.index('theorem '+d['parent_theorem'])+len('theorem '+d['parent_theorem']);header=prior[start:prior.index(' := by',start)]
 ck('parent.header',header,d['parent_header']);ck('parent.telescope',d['current_header'].startswith(d['exact_telescope']+' :\\n'))
 expected=d['exact_telescope']+' :\\n    ('+d['entire_parent_conclusion'].strip()+') ∧\\n    '+d['added_conclusion'];ck('parent.full_conclusion',d['current_header'],expected)
 current=next(t for t in x['theorems'] if t['name']=='same_twelve_matched_three_rows');ck('parent.actual_current',current['compact'],d['current_header'])
 ck('boundary.no_extra_room','(hi : i < V)'in current['compact'] and '(hi : i + 2 < V)'not in current['compact']);ck('boundary.original_head','(hA0 : A 0 ≤ 9)'in current['compact'])
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',''.join(raw(n).decode() for n in assembly['ordered_parts']),s)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker);(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Three remaining matched Twelve rows\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed on the first attempt; all27 dependency objects remain unchanged. Exact helper copies, two scalar adaptations and one public proof adaptation are separately recorded. No old suite or native pipeline was rerun.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
