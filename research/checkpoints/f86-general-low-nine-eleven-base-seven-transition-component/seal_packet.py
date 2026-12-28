from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil,re
r=Path(__file__).resolve().parent;m='LowNineElevenSevenTransition'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def decls(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s));return {x.group(1):s[x.start():ms[i+1].start()if i+1<len(ms)else len(s)].rstrip()for i,x in enumerate(ms)}
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('Sixteen','/workspace/scratch/uniform-low-nine-sixteen-0001','LowNineSixteenTransition','48d5576b90b82a274d04fe0767ea1daba869ccd7'),
 ('SixReturn','/workspace/scratch/uniform-six-nine-zero-obstruction-0001','SixNineZeroReturn','639ebc567bb625a7f6b7aeecdd03bb0895c59394'),
 ('LowNine','/workspace/scratch/uniform-low-nine-seven-0001','LowNineSevenTransition','4246bee2d2efd011ce7132c7b26efb2506bd9d65'),
 ('SixPort','/workspace/scratch/uniform-twelve-six-exclusion-0001','TwelveSixPortExclusion','298ef7e4d67080779c38952657c2a4ff181a295e'),
 ('Twelve','/workspace/scratch/uniform-twelve-state-exit-0001','TwelveStateExitRestriction','5515c9d36ff3426867326e4e7acf55148c5c5e17'),
 ('Three','/workspace/scratch/uniform-twelve-three-rows-0001','TwelveThreeRowSupport','f2feff444c82a43a3d5c32d30bf86158f0703109'),
 ('Boundary','/workspace/scratch/root64-uniform-one-boundary','UniformOneBoundary','0a5c5084452cc91d94731060c3d1725aa0263a81'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier reused without recompilation or global admission.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Twelve.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']]+[{'name':'base_seven_predecessor_lower','source':'reference/SixReturn.lean'}],'reused_public_apis':['same_next_carries_100_reflected_011_rows','same_matched_ancestor_transfer','matched_terminal_room','same_reflected_r_zero_from_upper_sixteen'],'qualified_scalar_adaptation':'FIVE_LOWER_SCALAR_ADAPTATION.json','source':v['source'],'audit':v['audit']})
old=decls((r/'reference/Three.lean').read_text())['six_lower_two_zero_impossible'];new=decls((r/(m+'.lean')).read_text())['five_lower_two_zero_impossible'];expected=old.replace('six_lower_two_zero_impossible','five_lower_two_zero_impossible',1).replace('(hx : 6 ≤ x)','(hx : 5 ≤ x)',1);assert expected==new
write('FIVE_LOWER_SCALAR_ADAPTATION.json',{'schema':1,'supplier':'reference/Three.lean','before':old,'after':new,'operations':[{'before':'six_lower_two_zero_impossible','after':'five_lower_two_zero_impossible','count':1},{'before':'(hx : 6 ≤ x)','after':'(hx : 5 ≤ x)','count':1}],'qualification':'Exact proof body reused with the weaker incoming lower bound5; current compile/replay/literal audit checks this strengthening.'})
scope='Uniform SAME-history transition from StateFrame9-9-9 with low carries100/reflected011, P_i=11 and matched ancestor base7. Existing six-row support and all actual predecessor/ancestor ports are retained. The next U6/P13 row contradicts the reflected R carry using the incoming upper bound13. The U8/Q9 row contradicts two zero high cuts using the actual P6 orP15 lower bound5. The Q15 row contradicts the actual upper bound16. Three rows remain: (4,9,9,9,0,1,1),(8,18,17,14,1,1,0),(9,9,9,9,0,1,1). The U8 port explicitly retains the lower carry mismatch at P6 or normal matched-base8/P15. The U9 port retains P7/matched0 orP16/matched9. Q9 preserves the SAME future frame. Width is derived internally; the Q14 exit remains open.'
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[],'actual_processes':3,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|NextRows|TwelveNextRows|LowNineElevenSevenRows|ElevenSevenPorts')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('FIVE_LOWER_SCALAR_ADAPTATION.json');old=d['before'];current=old
 for i,op in enumerate(d['operations']):ck('scalar.forward_count.'+str(i),current.count(op['before']),op['count']);current=current.replace(op['before'],op['after'],op['count'])
 ck('scalar.exact_forward',current,d['after']);ck('scalar.source',decls(s)['five_lower_two_zero_impossible'],d['after']);ck('scalar.supplier',decls(raw(d['supplier']).decode())['six_lower_two_zero_impossible'],old)
 for i,op in reversed(list(enumerate(d['operations']))):ck('scalar.inverse_count.'+str(i),current.count(op['after']),op['count']);current=current.replace(op['after'],op['before'],op['count'])
 ck('scalar.exact_inverse',current,old)
 final=next(t for t in x['theorems']if t['name']=='same_low_nine_eleven_seven_transition');ck('final.no_assumed_membership','hUValues'not in final['compact']);ck('final.derived_membership','have values :'in s)
 ck('final.no_extra_room','(hi : i < V)'in final['compact']and '(hi : i + 2 < V)'not in final['compact']);ck('final.original_head','(hA0 : A 0 ≤ 9)'in final['compact']);ck('final.same_state','StateFrame U L i 9 9 9 1 0 0 0 1 1'in final['compact']);ck('final.same_ancestor','(hPi : P i = 11) (hMatch : Matched A V i 7)'in final['compact'])
 ck('final.lower_mismatch_retained','carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1'in s);ck('final.explicit_remaining_exit','q = 14'in s)
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',assembly['separator'].join(raw(n).decode()for n in assembly['ordered_parts']),s)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker);(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Matched P11/base7 transition from the low-carry nine state\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed; all31 dependency objects remain unchanged. Six exact private copies and the two-operation scalar strengthening are recorded. No historical suite or native pipeline was rerun.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
