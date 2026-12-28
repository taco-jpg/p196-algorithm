from pathlib import Path
import hashlib,json,os,shutil
root=Path(__file__).resolve().parent;native=root/'native';native.mkdir(exist_ok=True)
prior=Path('/workspace/scratch/root468-lower-nine-reflected-zero165/native')
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def save(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
assert not (native/'LEAN_VERIFICATION.json').exists() and not (native/'PRELAUNCH_AUTHORITY.json').exists()
inputs=json.loads((prior/'INPUT_BINDINGS.json').read_text());old_objects=inputs['objects']
objects=native/'objects';objects.mkdir(exist_ok=True)
current=[]
for x in old_objects:
 y=json.loads(json.dumps(x));relative=x.get('relative_path') or x['module'].replace('.','/')+'.olean';target=objects/relative;target.parent.mkdir(parents=True,exist_ok=True)
 if not target.exists():os.link(x['path'],target)
 assert pin(target)==x['binding'];y['path']=str(target);y['restoration_source']=x['path'];y['relative_path']=relative;current.append(y)
extra=prior/'objects/LowerNineReflectedZeroExclusion.olean';target=objects/extra.name
if not target.exists():os.link(extra,target)
assert pin(target)['sha256']=='52f992d0c23035c5c8b965f08bd6030307ca610a5099ff875f063230ade2f506'
current.append({'module':'LowerNineReflectedZeroExclusion','relative_path':extra.name,'path':str(target),'restoration_source':str(extra),'binding':pin(target),'permissions':target.stat().st_mode&0o777,'checked_commit':'4617c1ad731b138ebd94771e6d9a78fb9502ab9a','readback_commit':'2ea62dfa2d5afbf32ddc26ddd4ca9a365c8143e7'})
assert len(current)==len({x['module'] for x in current})==61
module='LowerNineFiniteMatchedExit';source=native/'source';source.mkdir(exist_ok=True)
sources={}
for kind,name in [('source',module+'.lean'),('audit',module+'Audit.lean')]:
 shutil.copy2(root/'source_packet'/name,source/name);sources[kind]={'path':str(source/name),'relative_path':name,'binding':pin(source/name),'permissions':(source/name).stat().st_mode&0o777}
sourcepub=json.loads((root/'PUBLICATION_COMPLETE.json').read_text());rb=json.loads((root/'READBACK_COMPLETE.json').read_text())
inputs.update({'status':'DISABLED_FIRST_NATIVE_PREPARATION','source_commit':sourcepub['commit'],'source_root':sourcepub['root'],'source_readback':rb['commit'],'source_readback_root':rb['root'],'module':module,'object_count':61,'objects':current,'sources':sources,'native_processes_started':0,'explicit_imports':['LowerNineReflectedZeroExclusion'],'explicit_project_imports':['LowerNineReflectedZeroExclusion']})
inputs['search_path']['LEAN_PATH']=str(objects)+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
save(native/'INPUT_BINDINGS.json',inputs)
history=json.loads((prior/'PRIOR_ATTEMPT_HISTORY.json').read_text())
history.update({'scope':'Finite lower-nine matched exit; all previous lower-nine execution history carried','prior_native_attempts':4,'prior_comparable_native_seconds':'137.91408537699588','prior_full_history_lower_bound_seconds':'185.96711748299588','last_checked_component':'4617c1ad731b138ebd94771e6d9a78fb9502ab9a','last_checked_readback':'2ea62dfa2d5afbf32ddc26ddd4ca9a365c8143e7','last_canonical_wrapper_seconds':'45.03517065','last_canonical_native_seconds':'22.542355256','last_canonical_native_processes':3})
save(native/'PRIOR_ATTEMPT_HISTORY.json',history)
before=(prior/'verify_three_stages_fence2.py').read_text();after=before
changes=[('len(inputs[\'objects\'])==60','len(inputs[\'objects\'])==61'),("'input_objects':60","'input_objects':61"),("authority['fence']==2","authority['fence']==1"),("authority['task']['fence']==2","authority['task']['fence']==1"),('p196-f86-lower-nine-reflected-zero-exclusion','p196-f86-lower-nine-finite-matched-exit'),('3d81569cc4230b6222d262c4f355fbb7cf22c4c2',sourcepub['commit']),("('runner','verify_three_stages_fence2.py')","('runner','verify_three_stages.py')"),("module=='LowerNineReflectedZeroExclusion'","module=='LowerNineFiniteMatchedExit'"),("['UpperTenLowerNineSuccessor']","['LowerNineReflectedZeroExclusion']"),('140.93194683299588','185.96711748299588'),('115.37173012099588','137.91408537699588'),("names=['same_lower_nine_reflected_carry_one','same_lower_nine_next_eighteen_impossible','same_u26_nine_one_fourteen_lower_nine_eighteen_excluded']","names=['one_zero_head_forces_eight','same_lower_nine_has_finite_matched_exit','same_u26_nine_one_fourteen_lower_has_finite_matched_exit']"),('P196.Research.LowerNineReflectedZeroExclusion.','P196.Research.LowerNineFiniteMatchedExit.')]
for a,b in changes:
 assert after.count(a)==1,(a,after.count(a));after=after.replace(a,b,1)
inverse=after
for a,b in reversed(changes):
 assert inverse.count(b)==1,(b,inverse.count(b));inverse=inverse.replace(b,a,1)
assert inverse==before
(native/'verify_three_stages.py').write_text(after)
delta={'schema':1,'baseline_checked':'4617c1ad731b138ebd94771e6d9a78fb9502ab9a','baseline_runner':pin(prior/'verify_three_stages_fence2.py'),'current_runner':pin(native/'verify_three_stages.py'),'exact_changes':changes,'complete_inverse':True,'resource_limits_unchanged':True,'new_processes_started':0}
save(native/'RUNNER_EXACT_DELTA.json',delta)
record={'schema':1,'status':'DISABLED_FIRST_NATIVE_PREPARATION','source':sourcepub,'source_readback':rb,'objects_physical_exact':61,'runtime1476_map_reused_exact':True,'runner_inverse_changes':len(changes),'current_source_files':sources,'prior_comparable_native_seconds':'137.91408537699588','prior_full_history_lower_bound_seconds':'185.96711748299588','historical_first_wrapper_overhead':'UNKNOWN','cost_reset':False,'authority_present':False,'native_processes_started':0,'independent_source_review_pending':True,'P196':'UNDECIDED'}
save(native/'ROOT_PREPARATION_REVIEW.json',record)
packet=native/'preparation_packet';packet.mkdir(exist_ok=True)
for name in ['INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','verify_three_stages.py','RUNNER_EXACT_DELTA.json','ROOT_PREPARATION_REVIEW.json']:
 shutil.copy2(native/name,packet/name)
for x in sources.values():shutil.copy2(x['path'],packet/Path(x['path']).name)
shutil.copy2(root/'PREPARE_NATIVE.py',packet/'PREPARE_NATIVE.py')
manifest={p.name:pin(p) for p in sorted(packet.iterdir()) if p.is_file()};save(native/'PREPARATION_MANIFEST.json',manifest)
print(json.dumps({'files':len(manifest),'objects':61,'runner':pin(native/'verify_three_stages.py'),'inputs':pin(native/'INPUT_BINDINGS.json'),'source':sources,'disabled':True}))
