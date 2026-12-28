from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil,difflib
r=Path(__file__).resolve().parent;m='SixNineZeroReturn'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('LowNine','/workspace/scratch/uniform-low-nine-seven-0001','LowNineSevenTransition','4246bee2d2efd011ce7132c7b26efb2506bd9d65'),
 ('Twelve','/workspace/scratch/uniform-twelve-state-exit-0001','TwelveStateExitRestriction','5515c9d36ff3426867326e4e7acf55148c5c5e17'),
 ('Boundary','/workspace/scratch/root64-uniform-one-boundary','UniformOneBoundary','0a5c5084452cc91d94731060c3d1725aa0263a81'),
 ('Four','/workspace/scratch/uniform-future-nine-four-transition-0001','FutureNineFourTransition','bd5391bc0b7a5e48d6f2772f88622798d45219e3'),
 ('Ports','/workspace/scratch/uniform-nine-matched-ancestor-ports-0001','NineMatchedAncestorPorts','3c226acbe7cf4afbf72fca703b8a549fc4e4fe28'),
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61'),
 ('Seven','/workspace/scratch/uniform-future-nine-seven-transition-0001','FutureNineSevenTransition','ca1af541241461ec3507f18b44ba2c86a787d4ce')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier reused without recompilation or global admission.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Twelve.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']],'reused_public_apis':['frame_next_support_and_nine_preservation','same_matched_ancestor_transfer','matched_terminal_room'],'source':v['source'],'audit':v['audit'],'failed_source_history':'FAILED_DRAFT_SOURCE_DELTA.json'})
scope='Uniform SAME-history return from StateFrame6-14-9 with low carries100/reflected111, P_i=9, low P_i=1, reflected-after P=0 and matched ancestor base0. The original attempted False theorem was rejected: an omitted next row17-14-9-Q9 survives the scalar equations. The corrected checked theorem excludes only the other next row18-16-14 via SAME P8/matched8 and derives the actual surviving StateFrame17-14-9/P7/matched7. A second uniform step returns to RunFrame9-9-9 with SAME P11, low P0, reflected P1 and matched ancestor base4. Both interior widths are derived from the head bound and matched ancestor. No extra successor-membership or realizability premise. This is a finite state return, not global branch closure.'
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[{'directory':'failed_attempt1','compile_returncode':1,'seconds':16.6441615549993,'qualification':'Rejected incomplete scalar classification and unused binder; no theorem accepted from failed elaboration.'}],'actual_processes':4,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
old=(r/'failed_attempt1/SixNineZeroObstruction.lean').read_text();new=(r/(m+'.lean')).read_text()
write('FAILED_DRAFT_SOURCE_DELTA.json',{'schema':1,'historical_source':'failed_attempt1/SixNineZeroObstruction.lean','current_source':m+'.lean','before':old,'after':new,'forward':'Replace the complete rejected source with the recorded current source. This changes the public result from False to a two-step return; it is not a cosmetic elaboration repair.','inverse':'Replace exact after with exact before.','complete_unified_diff':''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='rejected',tofile='current'))})
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text().replace('FourFrame|TwoNextRows','FourFrame|TwoNextRows|StateFrame|NextRows|TwelveNextRows')
checker=checker.replace("'actual_processes':3,'failed_compiles':0", "'actual_processes':4,'failed_compiles':1")
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" d=js('FAILED_DRAFT_SOURCE_DELTA.json');old=raw(d['historical_source']).decode();ck('failed_source.before',d['before'],old);ck('failed_source.after',d['after'],s);ck('whole_inverse',s.replace(d['after'],d['before'],1),old)
 f=js('failed_attempt1/LEAN_VERIFICATION.json');ck('failure.status',f['status'],'FAILED');ck('failure.only_compile',len(f['stages']),1);ck('failure.returncode',f['stages'][0]['returncode'],1);ck('failure.log',fp(raw('failed_attempt1/compile.log'))['sha256'],f['stages'][0]['log_sha256'])
 ck('failure.original_source',fp(old.encode()),f['source']);ck('failure.original_audit',fp(raw('failed_attempt1/SixNineZeroObstructionAudit.lean')),f['audit'])
 ck('failure.scalar_row',((17+0)//10,(14+0)//10,(9+1)//10,17%10+(17+0)%10,(14+1)%10+(14+0)%10,9%10+(9+1)%10),(1,1,1,14,9,9))
 ck('failure.exact_retained_eighteen_proof',decls(s)['same_matched_eight_cannot_have_state_eighteen'],decls(old)['same_matched_eight_cannot_have_state_eighteen'])
 os=old.index('theorem same_six_nine_zero_match_impossible')+len('theorem same_six_nine_zero_match_impossible');oh=old[os:old.index(' := by',os)]
 final=next(t for t in x['theorems']if t['name']=='same_six_nine_zero_match_returns_run');ck('final.same_original_telescope',oh.rsplit(' : False',1)[0],final['compact'].rsplit(' :\\n',1)[0])
 ck('final.no_assumed_successor_membership','hUValues'not in final['compact']);ck('final.no_extra_room','(hi : i < V)'in final['compact']and '(hi : i + 2 < V)'not in final['compact'])
 ck('final.same_future','(hQ : Admissible L (Q U L))'in final['compact'] and 'hsmall' in final['compact']);ck('final.actual_return','RunFrame U L (i + 2)'in final['compact']and 'Matched A V (i + 2) 4'in final['compact'])
 ck('assembly',raw('SOURCE_PREFIX.lean.txt').decode()+raw('SCALARS.lean.txt').decode()+'\\n'+raw('PUBLIC_PROOFS.lean.txt').decode(),s)
"""
assert marker in checker;checker=checker.replace(marker,extra+marker);(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Matched base-zero six-state return\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed; all29 dependency objects remain unchanged. The complete failed first attempt is preserved. Five exact private row copies are recorded. No historical suite or native pipeline was rerun.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
