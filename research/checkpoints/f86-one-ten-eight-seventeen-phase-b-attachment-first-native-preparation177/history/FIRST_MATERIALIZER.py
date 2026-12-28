from pathlib import Path
import ast,hashlib,json,os,stat
ROOT=Path('/workspace/scratch/cap-full-phase-b-attachment-first-native177')
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def textfp(t):
 b=t.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(name,data):
 p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True);t=json.dumps(data,indent=2,ensure_ascii=False)+'\n'
 if p.exists():assert p.read_text()==t,str(p)
 else:p.write_text(t)
 return t
spec=json.loads((ROOT/'INPUT_BUILD_SPEC.json').read_text())
oldpath=Path(spec['baseline_map_path']);assert pin(oldpath)==spec['baseline_map_binding']
old=json.loads(oldpath.read_text());phase=json.loads(Path(spec['phase_map_path']).read_text())
oldby={x['module']:x for x in old['objects']}
assert len(oldby)==118 and len(phase['objects'])==99
assert all(x['module'] in oldby and x['binding']==oldby[x['module']]['binding'] for x in phase['objects'])
assert phase['runtime_and_standard']==old['runtime_and_standard']
records=[];objects=[]
for original in old['objects']+spec['extra_objects']:
 x=dict(original);source=Path(x['path']);dest=ROOT/'objects'/(x['module'].replace('.','/')+'.olean')
 assert stat.S_ISREG(source.lstat().st_mode),str(source)
 actual=pin(source);assert actual==x['binding'],str(source)
 assert source.stat().st_mode&0o777==x['permissions'],str(source)
 dest.parent.mkdir(parents=True,exist_ok=True)
 if not dest.exists():os.link(source,dest)
 assert os.path.samefile(source,dest),str(dest)
 assert dest.stat().st_mode&0o777==x['permissions']
 x['baseline_path']=str(source);x['path']=str(dest);x['restoration']='hardlink_to_exact_baseline_path';objects.append(x)
 records.append({'module':x['module'],'path':str(dest),'baseline_path':str(source),'binding':actual,'permissions':x['permissions'],'same_inode':True,'pass':True})
assert len(objects)==121 and len({x['module'] for x in objects})==121
values=dict(spec['metadata']);values['objects']=objects;values['runtime_and_standard']=old['runtime_and_standard']
inp={k:values[k] for k in spec['current_input_keys']}
inptext=json.dumps(inp,indent=2,ensure_ascii=False)+'\n';assert textfp(inptext)==spec['expected_current_input']
p=ROOT/'INPUT_BINDINGS.json'
if p.exists():assert p.read_text()==inptext
else:p.write_text(inptext)
runtime_results=[];observed=[]
for index,x in enumerate(inp['runtime_and_standard']):
 actual=pin(x['path']);expected={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
 assert actual==expected,x['path']
 assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
 observed.append({'path':x['path'],'binding':actual,'permissions':x['permissions']});runtime_results.append({'index':index,'pass':True})
source_results=[]
for role,x in inp['sources'].items():
 p=Path(x['path']);assert pin(p)==x['binding'],role
 p.chmod(x['permissions']);assert p.stat().st_mode&0o777==x['permissions']
 source_results.append({'role':role,'path':str(p),'binding':pin(p),'permissions':x['permissions'],'pass':True})
delta=json.loads((ROOT/'CURRENT_RUNNER_DELTA.json').read_text());runner=(ROOT/'verify_six_stages.py').read_text();baseline=(ROOT/'history/BASELINE_VERIFY_SIX_STAGES.py').read_text()
assert textfp(runner)==delta['current']
assert all(textfp(baseline)[k]==delta['baseline'][k] for k in ['bytes','sha256','git_blob_sha1','mode'])
forward=baseline
for op in delta['groups']:
 assert forward[op['offset']:op['offset']+len(op['before'])]==op['before']
 forward=forward[:op['offset']]+op['after']+forward[op['offset']+len(op['before']):]
assert forward==runner
inverse=runner
for op in reversed(delta['groups']):
 assert inverse[op['offset']:op['offset']+len(op['after'])]==op['after']
 inverse=inverse[:op['offset']]+op['before']+inverse[op['offset']+len(op['after']):]
assert inverse==baseline
ast.parse(runner)
authority=json.loads((ROOT/'PRELAUNCH_AUTHORITY.json').read_text());pub=json.loads((ROOT/'PRELAUNCH_PUBLICATION.json').read_text())
assert authority['native_enabled'] is False and authority['fence']==authority['task']['fence']==5
assert authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'
assert authority['agent']==authority['task']['agentNumber']==468
assert authority['root_review_complete'] is False and pub['commit'] is None
assert not (ROOT/'ACTIVATION_CONSUMED.json').exists() and not (ROOT/'LEAN_VERIFICATION.json').exists()
assert 3 in os.sched_getaffinity(0)
for mod in inp['component_order']:assert not (ROOT/'objects'/(mod+'.olean')).exists()
report={'schema':1,'status':'PASS_DISABLED_CURRENT_PHYSICAL_MATERIALIZATION','input_map':pin(ROOT/'INPUT_BINDINGS.json'),'objects':records,'object_count':121,'runtime_count':len(runtime_results),'runtime_results':runtime_results,'runtime_observed_serialization':textfp(json.dumps(observed,sort_keys=True,separators=(',',':'))+'\n'),'sources':source_results,'source_count':4,'runner':pin(ROOT/'verify_six_stages.py'),'exact_forward_inverse_groups':len(delta['groups']),'python_ast_parse':True,'cpu':3,'allowed_affinity':sorted(os.sched_getaffinity(0)),'native_processes':0,'controller_executed':False,'authority_disabled':True,'parent118_retained':True,'phase99_subset_verified':True,'added_checked_outputs':3}
save('PHYSICAL_MATERIALIZATION.json',report)
print(json.dumps({'status':report['status'],'root':str(ROOT),'objects':121,'runtime':len(runtime_results),'sources':4,'inverse_groups':len(delta['groups']),'native_processes':0,'receipt':pin(ROOT/'PHYSICAL_MATERIALIZATION.json')}))
