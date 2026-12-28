from pathlib import Path
import ast,base64,gzip,hashlib,json,shutil
r=Path(__file__).resolve().parent;m='FutureNineGlobalCuts'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,x):p=r/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((r/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
refs=[]
for label,d,module,commit in [
 ('Frame','/workspace/scratch/uniform-future-nine-frame-0001','FutureNineFrame','694ca765bba8e9e318db8d49526021c090be9c61'),
 ('FirstExit','/workspace/scratch/uniform-future-nine-first-exit-0001','FutureNineFirstExit','949ba8ab6cfa1e1c3088eaaa96d406e64842ea04')]:
 d=Path(d);(r/'reference').mkdir(exist_ok=True)
 for old,new in [(module+'.lean',label+'.lean'),(module+'Audit.lean',label+'Audit.lean'),('LEAN_VERIFICATION.json',label+'_LEAN_VERIFICATION.json')]:shutil.copyfile(d/old,r/'reference'/new)
 refs.append({'label':label,'source':'reference/'+label+'.lean','audit':'reference/'+label+'Audit.lean','record':'reference/'+label+'_LEAN_VERIFICATION.json','immutable_commit':commit,'qualification':'Exact checked supplier reused without recompilation or global admission.'})
write('SOURCE_PROVENANCE.json',{'schema':1,'author':'uniform_gluing','references':refs,'exact_private_copies':[{'name':n,'source':'reference/Frame.lean'}for n in ['row_bit','row_high','row_low','row_ng','row_grow']],'reused_public_apis':['frame_next_support_and_nine_preservation','actual_frame_has_first_exit'],'source':v['source'],'audit':v['audit']})
scope='Uniform necessary future carries for every actual Frame, with SAME q/B/C witnesses. The existing actual first-exit theorem supplies a finite non-nine exit. A hypothetical reflected B carry1 propagates the actual Frame and that carry to every later interior index, contradicting the existing first exit. Thus the reflected B carry is0, C_i is9, and the reflected C carry is1. No additional width, ancestor, realizability or exit premise is introduced. This strengthens the generic future interface, but does not itself exclude the original196 branch.'
write('RESULT_AND_SCOPE.json',{'schema':1,'module':m,'status':v['status'],'scope':scope,'source':v['source'],'audit':v['audit'],'object':v['object'],'stages':v['stages'],'axioms':v['axioms'],'failed_attempts':[],'actual_processes':3,'current_independent_review':None,'accepted_global_pool_change':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
write('ASSEMBLY_RECIPE.json',{'ordered_parts':['SOURCE_PREFIX.lean.txt','NEW_PROOFS.lean.txt'],'source':m+'.lean'})
b=(r/(m+'.olean')).read_bytes();assert fp(b)==v['object'];z=gzip.compress(b,mtime=0);t=base64.b64encode(z).decode()+'\n';carrier=m+'.olean.gz.b64.txt';(r/carrier).write_text(t)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip-base64','path':carrier,'text_carrier':fp(t.encode()),'compressed':fp(z),'object':fp(b),'decompression_limit_bytes':len(b)})
driver=(r/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));write('DEPENDENCY_OBJECTS.json',ast.literal_eval(node.value))
checker=Path('/workspace/scratch/uniform-future-nine-two-transition-0001/AUTHOR_DATA_CHECKER.py').read_text()
marker=" ck('pool',v['accepted_global_pool_change'],0);"
extra=""" assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',''.join(raw(n).decode() for n in assembly['ordered_parts']),s)
 ck('first_exit.actual_call','actual_frame_has_first_exit q L i hq hB hi hg hB0 hC0 hsmall hFrame' in s)
 ck('first_exit.no_new_exit_premise',all('(hExit'not in t['compact'] for t in x['theorems']))
 ck('same_witnesses.no_extra_functions',all('(q : Nat → Nat)' in t['compact'] and '(B :'not in t['compact'] and '(C :'not in t['compact'] for t in x['theorems']))
 ck('width.only_current_interior',all('(hi : i < L)' in t['compact'] and '(hi : i + 1 < L)'not in t['compact'] for t in x['theorems']))
 ck('original_frame_retained','Frame q L i ∧'in x['theorems'][1]['compact'])
"""
assert marker in checker;checker=checker.replace(marker,extra+marker)
(r/'AUTHOR_DATA_CHECKER.py').write_text(checker)
(r/'README.md').write_text('# Uniform future carries from the actual first exit\n\n'+scope+'\n\nStrict compile, official replay and fully expanded literal audit passed on the first attempt. Six dependency objects remain unchanged. Five exact row helpers and both existing generic public APIs are preserved with explicit provenance. No previous suite or native pipeline was rerun.\n')
exclude={m+'.olean','PUBLICATION_BUNDLE.json','PUBLICATION.json','AUTHOR_DATA_CHECKS.json','AUTHOR_DATA_INPUT_RECIPE.json'}
paths=sorted(str(p.relative_to(r))for p in r.rglob('*')if p.is_file()and p.name not in exclude and not p.name.startswith('CLOUD_TRANSFER_')and 'readback'not in p.parts)
write('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'paths':paths,'entrypoint':'AUTHOR_DATA_CHECKER.py','invocation':'python3 AUTHOR_DATA_CHECKER.py COMPONENT_DIRECTORY REPORT.json','scope':'Pure DATA; no native/controller/provider invocation.'})
print(json.dumps({'source':v['source'],'audit':v['audit'],'dependencies':len(ast.literal_eval(node.value)),'input_paths':len(paths)}))
