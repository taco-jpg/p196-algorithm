from pathlib import Path
import hashlib,json,re,shutil
B=Path(__file__).resolve().parent;P=B/'packet';P.mkdir(exist_ok=True)
OLD=Path('/workspace/scratch/root64-refined-rows-scalar120/packet')
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(p):return json.loads(Path(p).read_text())
def put(n,x):(P/n).write_text(json.dumps(x,indent=2)+'\n')
def blocks(s):
 ms=list(re.finditer(r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)',s,re.M));out={}
 for j,m in enumerate(ms):
  end=ms[j+1].start() if j+1<len(ms) else s.find('#print axioms',m.start())
  if end<0:end=len(s)
  raw=s[m.start():end];trim=raw.rstrip();out[m.group(1)]={'start':m.start(),'end':m.start()+len(trim),'text':trim,'header':trim.split(' :=',1)[0]}
 return out
source=(OLD/'FULL_SOURCE_REPAIRED.lean.txt').read_text();assert fp(OLD/'FULL_SOURCE_REPAIRED.lean.txt')['sha256']=='360a8039d3f4b6b4c282972f73b6ed662b1aa2abc7683e4e4b42d5dff54822e4'
old=blocks(source);edits={};maps=[];inputs={}
specs=[('eleven_twelve_future22_scalar','root64-refined-future22-scalar-repair118','RefinedFuture22ScalarIsolated','refined_future22_scalar','d02736be1a0f3754946a6400c9698626d143826b'),('eleven_twelve_forward_bound_scalar','root64-refined-forward-bound-scalar119','RefinedForwardBoundIsolated','refined_forward_bound_scalar','1102b8bd5e661c33fac7ad90a74d0e00025ee4f2'),('eleven_twelve_refined_scalar','root64-refined-rows-scalar120','RefinedRowsScalarIsolated','refined_rows_scalar','f2ecf5f4ab32c9ea3988bad69bec11d33c1c1b85')]
for private,d,module,theorem,commit in specs:
 p=Path('/workspace/scratch')/d;r=read(p/'LEAN_VERIFICATION.json');interface=read(p/'PUBLIC_INTERFACES.json')[theorem]
 assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(r['stages'])==3 and all(z['returncode']==0 and not z['timed_out'] for z in r['stages'])
 assert old[private]['header']==interface['header'].replace('theorem '+theorem,'private theorem '+private,1)
 assert fp(p/(module+'.olean'))==r['object']
 replacement=old[private]['header']+' := by\n  exact P196.Research.'+module+'.'+theorem+'\n    '+' '.join(interface['argument_names'])
 edits[private]=replacement;inputs[module+'.olean']={'module':module,'path':str(p/(module+'.olean')),'binding':r['object'],'result_commit':commit,'run':fp(p/'LEAN_VERIFICATION.json'),'source':r['source'],'audit':r['audit'],'axioms':r['axioms'],'stages':r['stages']}
 maps.append({'declaration':private,'same_exact_header':True,'supplier_module':module,'supplier_theorem':'P196.Research.'+module+'.'+theorem,'argument_names':interface['argument_names'],'original_argument_count':len(interface['argument_names']),'supplier_commit':commit,'new_native_supplier_processes':0})
for name,file in [('middle_predecessor_scalar',B/'MIDDLE_REPLACEMENT_BLOCK.lean.txt'),('eleven_twelve_future22_exclusions',B/'FUTURE22_REPLACEMENT_BLOCK.lean.txt')]:
 replacement=file.read_text().strip();assert replacement.split(' :=',1)[0]==old[name]['header'];edits[name]=replacement
result=source
for name,body in sorted(edits.items(),key=lambda z:old[z[0]]['start'],reverse=True):result=result[:old[name]['start']]+body+result[old[name]['end']:]
imports=''.join('import '+z[2]+'\n' for z in specs)
first=result.index('\n')+1;result=result[:first]+imports+result[first:]
new=blocks(result);assert len(new)==len(old)==50
inverse=result.replace(imports,'',1);inv_blocks=blocks(inverse)
for name in sorted(edits,key=lambda n:inv_blocks[n]['start'],reverse=True):inverse=inverse[:inv_blocks[name]['start']]+old[name]['text']+inverse[inv_blocks[name]['end']:]
assert inverse==source
for name,block in old.items():
 assert block['header']==new[name]['header']
 if name not in edits:assert block['text']==new[name]['text']
public='theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined'
assert source[source.index(public):]==result[result.index(public):]
(P/'FULL_SOURCE_REPAIRED.lean.txt').write_text(result)
shutil.copyfile(OLD/'FULL_SOURCE_REPAIRED.lean.txt',P/'FULL_SOURCE_BEFORE.lean.txt')
shutil.copyfile(OLD/'FULL_AUDIT_UNCHANGED.lean.txt',P/'FULL_AUDIT_UNCHANGED.lean.txt')
shutil.copyfile(OLD/'FULL_PUBLIC_SUFFIX_UNCHANGED.lean.txt',P/'FULL_PUBLIC_SUFFIX_UNCHANGED.lean.txt')
for name,body in edits.items():(P/(name+'.lean.txt')).write_text(body+'\n')
put('CHECKED_SCALAR_INPUTS.json',{'schema':1,'status':'EXACT_ALREADY_CHECKED_OBJECTS_ONLY','object_count':3,'objects':inputs,'new_native_supplier_processes':0})
put('EXACT_SOURCE_INVERSE.json',{'schema':1,'status':'PASS_COMPLETE_BYTE_INVERSE','before':fp(P/'FULL_SOURCE_BEFORE.lean.txt'),'after':fp(P/'FULL_SOURCE_REPAIRED.lean.txt'),'added_import_text':imports,'declarations':{n:{'before':old[n]['text'],'after':new[n]['text']} for n in edits},'restored_exact_full_source':True,'unmodified_public_suffix':True})
put('EXACT_SOURCE_COMPARISON.json',{'schema':1,'status':'PASS_SOURCE_COMPARISON_ONLY_FULL_UNCOMPILED','before':fp(P/'FULL_SOURCE_BEFORE.lean.txt'),'after':fp(P/'FULL_SOURCE_REPAIRED.lean.txt'),'audit':fp(P/'FULL_AUDIT_UNCHANGED.lean.txt'),'unchanged_public_suffix':fp(P/'FULL_PUBLIC_SUFFIX_UNCHANGED.lean.txt'),'total_declarations':50,'unchanged_headers':50,'original_declarations':47,'changed_original_bodies':sorted(edits),'unchanged_original_bodies':42,'unchanged_existing_private_helpers':3,'added_imports':[z[2] for z in specs],'new_public_hypotheses':0,'public_arguments':17,'original_premises':14,'original_implications':5,'scalar_calls':maps,'source_purpose':'Apply the already checked scalar proofs directly and normalize the two surrounding declarations; no old proof rerun.','full_compiled':False,'P196':'UNDECIDED'})
shutil.copyfile(B/'BUILD_REPAIRED_SOURCE.py',P/'BUILD_REPAIRED_SOURCE.py')
print(json.dumps({'status':'PASS_SOURCE_COMPARISON_ONLY_FULL_UNCOMPILED','source':fp(P/'FULL_SOURCE_REPAIRED.lean.txt'),'changed_original_bodies':5,'added_checked_inputs':3,'native_processes':0}))
