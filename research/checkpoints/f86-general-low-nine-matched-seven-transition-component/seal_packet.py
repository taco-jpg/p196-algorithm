from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil
r=Path(__file__).resolve().parent;m='LowNineSevenTransition'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('Three','/workspace/scratch/uniform-twelve-three-rows-0001','TwelveThreeRowSupport','f2feff444c82a43a3d5c32d30bf86158f0703109'),
 ('SixPort','/workspace/scratch/uniform-twelve-six-exclusion-0001','TwelveSixPortExclusion','298ef7e4d67080779c38952657c2a4ff181a295e'),
 ('Twelve','/workspace/scratch/uniform-twelve-state-exit-0001','TwelveStateExitRestriction','5515c9d36ff3426867326e4e7acf55148c5c5e17'),
 ('Boundary','/workspace/scratch/root64-uniform-one-boundary','UniformOneBoundary','0a5c5084452cc91d94731060c3d1725aa0263a81'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier reused without recompilation or global admission.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Twelve.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow','twelve_next_rows_scalar']],'reused_public_apis':['frame_next_support_and_nine_preservation','same_matched_ancestor_transfer','matched_terminal_room','same_reflected_r_zero_from_upper_sixteen'],'qualified_api_extraction':'ROW_API_EXTRACTION.json','source':v['source'],'audit':v['audit']})
scope='Uniform SAME-history transition from StateFrame9-9-9 with low carries100/reflected011, P_i=7 and matched ancestor base4. The existing six-row classifier is exposed through explicit actual-carry premises, with its exact scalar and actual proof suffix reused. The actual incoming lower bound removes U-next4/6; the remaining U-next8/9 values force P-next10/matched6 or P-next11/matched7, both with low P carry0 and reflected P carry1. The prior actual tail lemma excludes Q-next15. Three correlated rows remain: (8,17,14,9,0,0,1),(8,18,17,14,1,1,0),(9,9,9,9,0,1,1). A Q-next9 branch retains the SAME future Frame and exact next StateFrame. All room is derived from the original head bound and matched ancestor; no added successor-membership or realizability premise in the final transition. The Q14 exit remains open.'
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[],'actual_processes':3,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|NextRows|TwelveNextRows|LowNineSevenRows')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('ROW_API_EXTRACTION.json');prior=raw(d['supplier']).decode();body=d['exact_body_suffix'];ck('row.exact_supplier_suffix',body in prior);ck('row.exact_current_suffix',s.count(body),1)
 oldstart=prior.index('theorem '+d['source_theorem'])+len('theorem '+d['source_theorem']);oldheader=prior[oldstart:prior.index(' := by',oldstart)];oldconclusion=oldheader.rsplit(' :\\n',1)[1]
 generic=next(t for t in x['theorems'] if t['name']=='same_next_carries_100_reflected_011_rows');ck('row.entire_result_retained',generic['compact'].rsplit(' :\\n',1)[1],oldconclusion)
 final=next(t for t in x['theorems'] if t['name']=='same_low_nine_matched_seven_transition');ck('final.no_assumed_membership','hUValues'not in final['compact']);ck('final.derived_membership','have uValues :'in s)
 ck('final.no_extra_room','(hi : i < V)'in final['compact'] and '(hi : i + 2 < V)'not in final['compact']);ck('final.original_head','(hA0 : A 0 ≤ 9)'in final['compact'])
 ck('final.same_state','StateFrame U L i 9 9 9 1 0 0 0 1 1'in final['compact']);ck('final.same_ancestor','(hPi : P i = 7) (hMatch : Matched A V i 4)'in final['compact'])
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',''.join(raw(n).decode()for n in assembly['ordered_parts']),s)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker);(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Matched P7 transition from the low-carry nine state\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed; all28 dependency objects remain unchanged. Six exact private copies and the full prior actual row proof suffix are recorded. No historical suite or native pipeline was rerun.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
