from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil,re
r=Path(__file__).resolve().parent;m='ZeroNineSeventeenExit'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [('Bound','/home/agent/uniform-seventeen-nine-base-bound-0001','SeventeenNineBaseBound',None),('Phase','/home/agent/uniform-ancestor-phase-closure-0001','ActualAncestorPhaseClosure',None),('ZeroNine','/home/agent/uniform-zero-low-nine-phase-0001','ZeroLowNinePhase',None),('Boundary','/workspace/scratch/root64-uniform-one-boundary','UniformOneBoundary','0a5c5084452cc91d94731060c3d1725aa0263a81')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier reused without recompilation or global admission.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[],'reused_public_apis':['matched_terminal_room','same_zero_low_nine_four_predecessor_phase','same_matched_ancestor_phase_step','same_seventeen_nine_requires_large_matched_base'],'source':v['source'],'audit':v['audit'],'failure_history':['FAILED_ATTEMPT_CORRECTION.json','SECOND_FAILED_ATTEMPT_CORRECTION.json'],'pending_publication_qualification':'Three local suppliers and this component are checked with exact source/audit/object bindings; immutable publication is pending during the coordinated shared GitHub pause.'})
scope='Uniform SAME-history successor and exit restriction. For actual StateFrame9-9-9 with lows000/reflected111, P_i7 and a matched ancestor base0..9, U-next17 forces base<=3, Pnext9 with low0/reflected1, Matched-next(9-base), and StateFrame17-14-9 with lows000/reflected011. Its entire five-row future classification is retained at i+2, with P(i+2)=U(i+2)+10 and lowP(i+2)=0. If Q(i+2) is not9, then base<=1, U(i+2)=8 and P(i+2)=18; base0 gives matched-base9 at i+2 and base1 gives the explicit upper carry mismatch. Width is derived from the same matched-terminal theorem. No new width, successor-membership, realizability or original196 premise is introduced. The remaining base0/base1 exits are necessary cases, not declared realized or excluded.'
failed=[]
for k in [1,2]:
 f=json.loads((r/f'failed_attempt{k}/LEAN_VERIFICATION.json').read_text());failed.append({'record':f'failed_attempt{k}/LEAN_VERIFICATION.json','source':f['source'],'audit':f['audit'],'stages':f['stages'],'qualification':'Failed local elaboration caused by syntactically distinct successor function indices; exact source, audit, proof fragments and diagnostics are retained. Failed sorryAx output is not accepted.'})
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':failed,'actual_processes':5,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|SeventeenNextRows|AncestorPhase|LowerMismatch|UpperMismatch')
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" for k,deltaName in [(1,'FAILED_ATTEMPT_CORRECTION.json'),(2,'SECOND_FAILED_ATTEMPT_CORRECTION.json')]:
  prefix='failed_attempt'+str(k)+'/';failed=js(prefix+'LEAN_VERIFICATION.json');old=raw(prefix+m+'.lean').decode();delta=js(deltaName);current=old
  ck(prefix+'status',failed['status'],'FAILED');ck(prefix+'one_compile',len(failed['stages']),1);ck(prefix+'compile_rc',failed['stages'][0]['returncode'],1);ck(prefix+'source',fp(old.encode()),failed['source']);ck(prefix+'audit',fp(raw(prefix+m+'Audit.lean')),failed['audit']);ck(prefix+'log',fp(raw(prefix+'compile.log'))['sha256'],failed['stages'][0]['log_sha256']);ck(prefix+'audit_unchanged',raw(prefix+m+'Audit.lean'),a.encode())
  target=raw('failed_attempt2/'+m+'.lean').decode()if k==1 else s
  for i,op in enumerate(delta['operations']):ck(prefix+'forward_count.'+str(i),current.count(op['before']),op['count']);current=current.replace(op['before'],op['after'],op['count'])
  ck(prefix+'exact_forward',current,target)
  for i,op in reversed(list(enumerate(delta['operations']))):ck(prefix+'inverse_count.'+str(i),current.count(op['after']),op['count']);current=current.replace(op['after'],op['before'],op['count'])
  ck(prefix+'exact_inverse',current,old);ck(prefix+'operation_count',len(delta['operations']),2)
  for t in x['theorems']:
   begin=old.index('theorem '+t['name'])+len('theorem '+t['name']);ck(prefix+'public_type.'+t['name'],old[begin:old.index(' := by',begin)],t['compact'])
 header=x['theorems'][0]['compact'];ck('no_new_width_premise','(hi : i < V)'in header and '(hi : i + 1'not in header);ck('base_restriction','base ≤ 3 ∧ P (i + 1) = 9'in header);ck('exact_next_match','Matched A V (i + 1) (9 - base)'in header);ck('full_next_rows','SeventeenNextRows'in header);ck('actual_p_shift','P (i + 2) = U (i + 2) + 10'in header);ck('remaining_non_nine_exit','Q U L (i + 2) ≠ 9 →'in header and 'base ≤ 1 ∧ U (i + 2) = 8 ∧ P (i + 2) = 18'in header);ck('explicit_matched_or_mismatch','base = 0 ∧ Matched A V (i + 2) 9'in header and 'base = 1 ∧ UpperMismatch A V (i + 2)'in header)
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',assembly['separator'].join(raw(n).decode()for n in assembly['ordered_parts']),s)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker).replace("'actual_processes':3,'failed_compiles':0","'actual_processes':5,'failed_compiles':2");(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Uniform zero-low-nine seventeen exit ports\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed after two exact preserved local index-elaboration failures. All36 dependency objects remain unchanged. No private helper proof is copied; four checked public interfaces are reused. This component is not a global native admission. Publication is pending during the shared GitHub pause.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json','OFFLINE_SEAL.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
