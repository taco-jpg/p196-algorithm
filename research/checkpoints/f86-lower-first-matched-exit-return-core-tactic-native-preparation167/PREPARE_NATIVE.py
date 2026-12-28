from pathlib import Path
import hashlib,json,os,shutil
root=Path(__file__).resolve().parent;native=root/'native';native.mkdir(exist_ok=True)
prior=Path('/workspace/scratch/root468-lower-nine-finite-exit166-correction01/native')
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def save(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
assert not (native/'LEAN_VERIFICATION.json').exists() and not (native/'PRELAUNCH_AUTHORITY.json').exists()
inputs=json.loads((prior/'INPUT_BINDINGS.json').read_text());objects=native/'objects';objects.mkdir(exist_ok=True);current=[]
for x in inputs['objects']:
 y=json.loads(json.dumps(x));rel=x.get('relative_path') or x['module'].replace('.','/')+'.olean';target=objects/rel;target.parent.mkdir(parents=True,exist_ok=True)
 if not target.exists():os.link(x['path'],target)
 assert pin(target)==x['binding'];y.update({'path':str(target),'restoration_source':x['path'],'relative_path':rel});current.append(y)
extra=prior/'objects/LowerNineFiniteMatchedExit.olean';target=objects/extra.name
if not target.exists():os.link(extra,target)
assert pin(target)['sha256']=='dc49a314803cccb584772f195272fcfdfbe79692072e9654ce46c8a8acad3d1d'
current.append({'module':'LowerNineFiniteMatchedExit','relative_path':extra.name,'path':str(target),'restoration_source':str(extra),'binding':pin(target),'permissions':target.stat().st_mode&0o777,'checked_commit':'1b4a9f5dfd38c9c511437d38ab71d23c0db62dad','readback_commit':'0e1e838a79cdeb43728a76c8aba3b6560b7df9d1'})
assert len(current)==len({x['module'] for x in current})==62
module='LowerNineMatchedExitReturn';source=native/'source';source.mkdir(exist_ok=True);sources={}
for kind,name in [('source',module+'.lean'),('audit',module+'Audit.lean')]:
 shutil.copy2(root/'packet'/name,source/name);sources[kind]={'path':str(source/name),'relative_path':name,'binding':pin(source/name),'permissions':(source/name).stat().st_mode&0o777}
sp=json.loads((root/'PUBLICATION_COMPLETE.json').read_text());rb=json.loads((root/'READBACK_COMPLETE.json').read_text())
inputs.update({'status':'DISABLED_FIRST_NATIVE_PREPARATION','source_commit':sp['commit'],'source_root':sp['root'],'source_readback':rb['commit'],'source_readback_root':rb['root'],'module':module,'object_count':62,'objects':current,'sources':sources,'native_processes_started':0,'explicit_imports':['LowerNineFiniteMatchedExit'],'explicit_project_imports':['LowerNineFiniteMatchedExit']});inputs['search_path']['LEAN_PATH']=str(objects)+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean';save(native/'INPUT_BINDINGS.json',inputs)
history=json.loads((prior/'PRIOR_ATTEMPT_HISTORY.json').read_text());last=json.loads((prior/'LEAN_VERIFICATION.json').read_text())
history.update({'scope':'Lower first matched exit carry ports and continuation; all lower-nine execution history retained','prior_native_attempts':5,'prior_comparable_native_seconds':last['comparable_native_history_seconds'],'prior_full_history_lower_bound_seconds':last['full_history_cost_lower_bound_seconds'],'last_checked_component':'1b4a9f5dfd38c9c511437d38ab71d23c0db62dad','last_checked_readback':'0e1e838a79cdeb43728a76c8aba3b6560b7df9d1','last_canonical_wrapper_seconds':last['current_full_wrapper_seconds'],'last_canonical_native_seconds':last['current_comparable_native_seconds'],'last_canonical_native_processes':3});save(native/'PRIOR_ATTEMPT_HISTORY.json',history)
before=(prior/'verify_three_stages.py').read_text();after=before
changes=[("len(inputs['objects'])==61","len(inputs['objects'])==62"),("'input_objects':61","'input_objects':62"),('p196-f86-lower-nine-finite-matched-exit','p196-f86-lower-nine-first-matched-exit-carry-ports'),('9d49e24e59b168cf67552df19b465150d0fcac76',sp['commit']),("module=='LowerNineFiniteMatchedExit'","module=='LowerNineMatchedExitReturn'"),("['LowerNineReflectedZeroExclusion']","['LowerNineFiniteMatchedExit']"),('185.96711748299588','230.15121409299588'),('137.91408537699588','162.18757668499588'),("names=['one_zero_head_forces_eight','same_lower_nine_has_finite_matched_exit','same_u26_nine_one_fourteen_lower_has_finite_matched_exit']","names=['same_lower_first_matched_exit_return','same_u26_nine_one_fourteen_lower_matched_exit_return']"),('P196.Research.LowerNineFiniteMatchedExit.','P196.Research.LowerNineMatchedExitReturn.')]
for a,b in changes:assert after.count(a)==1,(a,after.count(a));after=after.replace(a,b,1)
inverse=after
for a,b in reversed(changes):assert inverse.count(b)==1,(b,inverse.count(b));inverse=inverse.replace(b,a,1)
assert inverse==before;(native/'verify_three_stages.py').write_text(after)
delta={'schema':1,'baseline_checked':'1b4a9f5dfd38c9c511437d38ab71d23c0db62dad','baseline_runner':pin(prior/'verify_three_stages.py'),'current_runner':pin(native/'verify_three_stages.py'),'exact_changes':changes,'complete_inverse':True,'resource_limits_unchanged':True,'new_processes_started':0};save(native/'RUNNER_EXACT_DELTA.json',delta)
record={'schema':1,'status':'DISABLED_FIRST_NATIVE_PREPARATION','source':sp,'source_readback':rb,'objects_physical_exact':62,'runtime1476_map_reused_exact':True,'runner_inverse_changes':10,'current_source_files':sources,'prior_comparable_native_seconds':'162.18757668499588','prior_full_history_lower_bound_seconds':'230.15121409299588','historical_first_wrapper_overhead':'UNKNOWN','cost_reset':False,'authority_present':False,'native_processes_started':0,'independent_source_review_pending':True,'P196':'UNDECIDED'};save(native/'ROOT_PREPARATION_REVIEW.json',record)
packet=native/'preparation_packet';packet.mkdir(exist_ok=True)
for name in ['INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','verify_three_stages.py','RUNNER_EXACT_DELTA.json','ROOT_PREPARATION_REVIEW.json']:shutil.copy2(native/name,packet/name)
for x in sources.values():shutil.copy2(x['path'],packet/Path(x['path']).name)
shutil.copy2(root/'PREPARE_NATIVE.py',packet/'PREPARE_NATIVE.py')
manifest={p.name:pin(p) for p in sorted(packet.iterdir()) if p.is_file()};save(native/'PREPARATION_MANIFEST.json',manifest)
print(json.dumps({'files':len(manifest),'objects':62,'runner':pin(native/'verify_three_stages.py'),'inputs':pin(native/'INPUT_BINDINGS.json'),'disabled':True}))
