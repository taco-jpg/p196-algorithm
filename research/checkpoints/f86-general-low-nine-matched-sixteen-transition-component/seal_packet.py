from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil,re
r=Path(__file__).resolve().parent;m='LowNineSixteenTransition'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('SixReturn','/workspace/scratch/uniform-six-nine-zero-obstruction-0001','SixNineZeroReturn','639ebc567bb625a7f6b7aeecdd03bb0895c59394'),
 ('LowNine','/workspace/scratch/uniform-low-nine-seven-0001','LowNineSevenTransition','4246bee2d2efd011ce7132c7b26efb2506bd9d65'),
 ('SixPort','/workspace/scratch/uniform-twelve-six-exclusion-0001','TwelveSixPortExclusion','298ef7e4d67080779c38952657c2a4ff181a295e'),
 ('Twelve','/workspace/scratch/uniform-twelve-state-exit-0001','TwelveStateExitRestriction','5515c9d36ff3426867326e4e7acf55148c5c5e17'),
 ('Boundary','/workspace/scratch/root64-uniform-one-boundary','UniformOneBoundary','0a5c5084452cc91d94731060c3d1725aa0263a81'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('Phase','/workspace/scratch/root64-uniform-nine-phase-transitions','UniformNinePhaseTransitions','06fe7bdd87a0cceb708cb923506ac76f24a570a0'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier reused without recompilation or global admission.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Twelve.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']]+[{'name':'base_nine_transfer_scalar','source':'reference/Phase.lean'}],'reused_public_apis':['same_next_carries_100_reflected_011_rows','matched_ancestor_transfer_scalar','matched_terminal_room','same_reflected_r_zero_from_upper_sixteen','same_six_nine_zero_match_returns_run'],'qualified_api_extraction':'MATCHED_THROUGH_NINE_EXTRACTION.json','source':v['source'],'audit':v['audit']})
old=(r/'reference/Ports.lean').read_text();new=(r/(m+'.lean')).read_text();a=old.index('theorem same_matched_ancestor_transfer\n');b=old.index('\ntheorem same_two_phase_ancestor_ports',a);before=old[a:b].strip();a=new.index('theorem same_matched_ancestor_transfer_through_nine\n');b=new.index('\ntheorem same_sixteen_base_nine_ports',a);after=new[a:b].strip()
write('MATCHED_THROUGH_NINE_EXTRACTION.json',{'schema':1,'supplier':'reference/Ports.lean','base_nine_supplier':'reference/Phase.lean','before':before,'after':after,'qualification':'The actual-column transfer through base8 is retained. The already checked Root base9 scalar is copied exactly and used only in the final base9 branch. This is an API exposure, not a duplicate new scalar claim.','forward_operations':['Rename public transfer endpoint','Widen base bound8 to9','Case split final scalar call at base<=8; use exact checked base9 scalar otherwise'],'shared_actual_prefix':before[before.index(' := by')+len(' := by'):before.index('  exact matched_ancestor_transfer_scalar')]})
scope='Uniform SAME-history transition from StateFrame9-9-9 with low carries100/reflected011, P_i=16 and matched ancestor base9. Existing six-row support is retained. Actual incoming predecessor and exact matched-ancestor transfer leave four rows: (6,14,9,9,1,1,1),(8,17,14,9,0,0,1),(8,18,17,14,1,1,0),(9,9,9,9,0,1,1). Next predecessor and matched-base ports are respectively9/base0,10/base1,11/base2. The U-next6 branch invokes the checked six-state return and reaches RunFrame/P11/matched4 at i+3. All required room is derived from the original head bound and matched states. No successor-membership or realizability premise in the final transition. The Q14 exit and other Q9 successor states remain explicit.'
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[],'actual_processes':3,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|NextRows|TwelveNextRows|LowNineSixteenRows')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('MATCHED_THROUGH_NINE_EXTRACTION.json');old=raw(d['supplier']).decode();ck('transfer.exact_before',d['before']in old);ck('transfer.exact_after',d['after']in s);ck('transfer.exact_actual_prefix',s.count(d['shared_actual_prefix']),1)
 ck('transfer.exact_base_nine_copy',decls(s)['base_nine_transfer_scalar'],decls(raw(d['base_nine_supplier']).decode())['base_nine_transfer_scalar'])
 final=next(t for t in x['theorems']if t['name']=='same_low_nine_matched_sixteen_transition');ck('final.no_assumed_membership','hUValues'not in final['compact']);ck('final.derived_membership','have values :'in s)
 ck('final.no_extra_room','(hi : i < V)'in final['compact']and '(hi : i + 2 < V)'not in final['compact']);ck('final.original_head','(hA0 : A 0 ≤ 9)'in final['compact'])
 ck('final.same_state','StateFrame U L i 9 9 9 1 0 0 0 1 1'in final['compact']);ck('final.same_ancestor','(hPi : P i = 16) (hMatch : Matched A V i 9)'in final['compact']);ck('final.actual_three_step_return','RunFrame U L (i + 3)'in final['compact']and 'Matched A V (i + 3) 4'in final['compact'])
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',assembly['separator'].join(raw(n).decode()for n in assembly['ordered_parts']),s)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker);(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Matched P16 transition from the low-carry nine state\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed; all30 dependency objects remain unchanged. Five exact row copies plus Root\'s exact base9 scalar are recorded. The rejected obstruction history remains in the referenced SixNineZeroReturn packet. No historical suite or native pipeline was rerun.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
