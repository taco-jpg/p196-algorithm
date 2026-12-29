import copy,hashlib,json
from pathlib import Path,PurePosixPath
R=Path(__file__).resolve().parent
D='reports/research/Direct196Nongrowth/VerifiedLObstructionAndNOPQProfiles'
PARENT='7afe85f1d02e78d3c81fca8ac04d6ac97d016440'
TREE='581f427ed71ed12bb052a7e9a027a71f98665a87'
rows=[];components=[];checks=[];caps={}
def read(p):return json.loads(Path(p).read_text())
def pin(p):
 b=Path(p).read_bytes();return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def add(path,p,component,evidence,local=None):
 assert not path.startswith('/') and '..' not in PurePosixPath(path).parts
 p={k:p[k]for k in ['git_blob','bytes','sha256']}
 if local:
  assert pin(local)==p,(path,local)
  checks.append({'path':path,'local_file':str(local),**p})
 rows.append({'path':D+'/'+path,'component':component,'pin':p,'custody':'wholeReadback','evidence':evidence})
def capsule(e):
 name,path,sha=e['name'],e['local'],e['complete'];later=e.get('later')
 p=pin(path);assert p['git_blob']==sha;d=read(path);caps[name]=d
 members=d.get('files',d.get('members'));assert isinstance(members,list)
 for m in members:
  rel=m.get('relative',m.get('path',m.get('id')));local=m.get('local_file',m.get('local_path'))
  if m.get('relative') and not local:local=m['path']
  assert later or m.get('full_readback') or m.get('producer_whole_readback') or m.get('pin',{}).get('full_readback') or m.get('remote_status')=='WHOLE_READ_CONFIRMED',(name,rel)
  add(name+'/'+rel,m.get('pin',m),name,later or sha,local)
 add(name+'/COMPLETE_MANIFEST.json',p,name,sha,path)
 components.append({'name':name,'complete':sha,'members':len(members),'status':d.get('status'),'later_custody_completion':later})
config=read(R/'COMPONENTS.json')
for e in config['capsules']:capsule(e)
for e in config['standalone']:
 p=pin(e['local']);assert p['git_blob']==e['git_blob'];add(e['path'],p,e['path'].split('/')[0],e['git_blob'],e['local'])
assert len(rows)==len({r['path']for r in rows})
unique={}
for r in rows:
 p=r['pin'];s=p['git_blob']
 if s in unique:assert unique[s]==p
 else:unique[s]=p
counts={'paths':len(rows),'distinct_blobs':len(unique),'distinct_bytes':sum(p['bytes']for p in unique.values()),'whole_read_blobs':len(unique),'pending':0}
manifest={'schema':'p196.root370.manifest.v112','rows':rows,'unique':list(unique.values()),**counts,'qualification':'All actual physical remote members. Frozen pending/computed-only labels remain; c5aa records later completion.'}
status={'schema':'p196.root370.checkpoint.v112','checkpoint':112,'parent':PARENT,'base_tree':TREE,'directory':D,'P196':'UNDECIDED','original_universal_false_obligations_open':7,'whole_original_branch_closures':0,'ownership':{'main':301,'root':370,'native_registry':365,'branch':'research/serotine91-continuation-1105-20261224'},'components':components,'artifact_counts':counts}
status.update(read(R/'STATUS_DETAILS.json'))
prev=read('/workspace/scratch/p196-root370-checkpoint111/STATUS.json')
status['environment']=prev['environment']
status['preserved_prior_holds']=prev.get('previous_unresolved_work',{})
status['NOPQ_actual_native_history']=caps['NOPQNative']['native']
status['NOPQ_family_active_seconds']=caps['NOPQNative']['cumulative_active_seconds']
status['L17_native']={k:caps['L17Native'][k]for k in ['module','source','audit','native_result','cumulative_active_seconds','cleanup_seconds','failed_native','repair','public_arities']}
status['current_minimal_native']=[]
for name in ['L9L14NongrowingNative','L9L14GrowingNative','L448918ObstructionNative','FifthBoundaryNative','M224811Native']:
 if name not in caps:continue
 d=caps[name];status['current_minimal_native'].append({'component':name,**{k:d[k]for k in ['module','source','audit','result','native_result','status','active_seconds','cumulative_active_seconds','cleanup_seconds','full_arities','publics','public_arities']if k in d}})
 if name=='M224811Native':
  n=read('/workspace/scratch/p196-387-M224811-native-v112/RESULT.json')
  status['current_minimal_native'][-1].update({'module':n['module'],'source':d['selected_source'],'audit':d['selected_audit'],'status':n['status'],'active_seconds':n['active_seconds'],'cleanup_seconds':n['cleanup_seconds'],'full_arities':[9,12]})
progress=copy.deepcopy(status);progress['schema']='p196.root370.current-progress.v112'
for n,d in [('STATUS.json',status),('CURRENT_PROGRESS.json',progress),('MANIFEST.json',manifest),('LOCAL_MEMBER_CHECK.json',{'schema':'p196-root370-local-check.v112','members':checks,'count':len(checks),'native_replays':0})]:(R/n).write_text(json.dumps(d,indent=2)+'\n')
(R/'README.md').write_text('# Checkpoint112: L-word obstruction and retained NOPQ profiles\n\nP196 remains undecided; all seven original universal-False obligations remain open.\n\n'+'\n\n'.join(status['mathematical_delta'])+'\n\nSTATUS.json records literal scope, actual native evidence, failures, costs and unresolved dependencies. MANIFEST.json lists every physical file. Exact objects are encoded; accepted dependencies were reused without proof replay.\n')
(R/'TREE_ARTIFACTS.json').write_text(json.dumps([{'path':r['path'],'mode':'100644','type':'blob','sha':r['pin']['git_blob']}for r in rows],indent=2)+'\n')
print(json.dumps({'counts':counts,'metadata':{n:pin(R/n)for n in ['STATUS.json','CURRENT_PROGRESS.json','MANIFEST.json','README.md','LOCAL_MEMBER_CHECK.json']},'local_checked':len(checks)},indent=2))
