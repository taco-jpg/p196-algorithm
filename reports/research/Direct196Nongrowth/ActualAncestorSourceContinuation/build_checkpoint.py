from pathlib import Path
import json,hashlib
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/actual_ancestor_source_checkpoint';D.mkdir(parents=True,exist_ok=True)
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
entries=[];seen=set()
def add(path,f,existing=False):
 f=Path(f);b=f.read_bytes();assert path not in seen;seen.add(path);entries.append(dict(path=path,local_path=str(f),pin=pin(b),binary=f.suffix=='.olean',existing_blob=existing))
sources=[]
for folder in ['paired_stop_three_room','actual_paired_stop_three_room','actual_first_ancestor_following']:
 base=R/'research_cache'/folder;p=json.loads((base/'SOURCE_PACKET.json').read_text());module=p['module'];short=module.split('.')[-1];prefix='research/Direct196Nongrowth/'+short+'/source_candidate';sources.append(dict(folder=folder,module=module,source_packet=pin((base/'SOURCE_PACKET.json').read_bytes()),source=p['source'],audit=p['audit'],status='SOURCE_ONLY_PENDING_NATIVE'))
 for f in sorted(base.iterdir()):
  if f.is_file() and f.name in {p['source_path'],p['audit_path'],'SOURCE_PACKET.json','SOURCE_PACKET_PIN.json','ENDPOINTS.json','CONSTRUCTION.json','CONCLUSION_DELTA.json','AUTHOR_CHECKS.json','AUTHOR_REVIEW.json','REPRODUCTION.json','build_source.py','PROOF.md','check_source.py','freeze_packet.py','audit_utils.py'}:add(prefix+'/'+f.name,f,f.name in {p['source_path'],p['audit_path'],'SOURCE_PACKET.json'})
 add('lean/'+module.replace('.','/')+'.lean',base/p['source_path'],True)
report='reports/research/Direct196Nongrowth/ActualAncestorSourceContinuation'
for n in ['AUDIT_CONTINUATION_2_LAUNCH.json','ODD_ONE_TEN_R1_ORIGINAL_LAUNCH.json','ODD_ONE_TEN_CORRIDOR_ACTIVATION_2.json','PAIRED_PREFIX_EXIT_ACTIVATION_1.json','ODD_TERMINAL_DEPARTURES_ACTIVATION_1.json','ROOT_AUDIT_CONTINUATION_REVIEW.json']:
 add(report+'/controls/'+n,R/'recovery'/n)
success=[]
for folder in ['odd_one_ten_corridor_native/attempt2','paired_prefix_exit_native/attempt1']:
 base=R/'research_cache'/folder;p=json.loads((base/'RESULT.json').read_text());assert p['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and all(s['status']=='PASS' for s in p['stages']);success.append(dict(module=p['module'],result=pin((base/'RESULT.json').read_bytes()),object_sha256=p['stages'][-1]['object_sha256'],status=p['status']))
 prefix=report+'/originals/'+folder.replace('/','_')
 for f in sorted(base.iterdir()):
  if f.is_file() and f.suffix in ['.json','.lean']:add(prefix+'/'+f.name,f)
 for f in sorted((base/'evidence').iterdir()):
  if f.is_file():add(prefix+'/evidence/'+f.name,f)
 target=base/'work'/p['module'].replace('.','/');add(prefix+'/work/'+p['module'].replace('.','/')+'.lean',target.with_suffix('.lean'));add(prefix+'/work/'+p['module'].replace('.','/')+'.olean',target.with_suffix('.olean'))
restore=R/'research_cache/root_ancestor_following';add(report+'/accepted_ancestor_restoration/RESTORATION.json',restore/'RESTORATION.json');add(report+'/accepted_ancestor_restoration/RESTORATION_INPUTS.json',restore/'RESTORATION_INPUTS.json')
for short in ['ElevenFiveFourMirroredNext','ElevenFiveFourMirroredNineAdvance','QNineCarryLocalControl']:
 for suffix in ['.lean','.olean']:add(report+'/accepted_ancestor_restoration/work/P196/Direct196Nongrowth/'+short+suffix,restore/'work/P196/Direct196Nongrowth'/(short+suffix),True)
state=dict(schema='p196-actual-ancestor-source-continuation-v1',status='P196_UNDECIDED',parent='aa4df64a4fb1a3e6d0e9f35905bcc220ca36bb64',base_tree='a63167cf71b5f10ccef619cb6cf43191477fd804',branch='research/serotine91-continuation-1105-20261224',accepted_before=235,accepted_after=235,acceptance_credit=0,sources=sources,completed_originals_pending_independent_admission=success,active_originals=[dict(module='actual13PairedExitR1',scope='same-object complete audit only',activation='a454b6004244b722612232e6e04dc02e99df1032',session=26805,cpu=0),dict(module='SevenElevenFiniteCorridor',scope='same-object complete audit only',activation='653cf165cbda54cdd0587e333ad103f2ca7d8abe',session=56526,cpu=1),dict(module='OddTerminalDepartures',scope='new original compile/replay/full audit',activation='628a0a3601aff7b3e961b49259065e13ae6b60a2',session=81855,cpu=2)],qualifications=['Actual status is a checkpoint snapshot. Later immutable results supersede active labels.','Prior timeout originals and rejected E1/E10 source remain immutable in parent aa4df64.','All new Lean sources remain research-branch candidates until complete admission.','Main and every accepted235 record remain unchanged.'],entries=entries)
(D/'MANIFEST.json').write_text(json.dumps(state,indent=2)+'\n');add(report+'/MANIFEST.json',D/'MANIFEST.json');add(report+'/build_checkpoint.py',Path(__file__))
tree=[];large=[]
for e in entries:
 x=dict(path=e['path'],mode='100644',type='blob')
 if e['existing_blob'] or e['binary'] or e['pin']['bytes']>90000:
  x['sha']=e['pin']['git_blob']
  if not e['existing_blob']:large.append(e)
 else:x['content']=Path(e['local_path']).read_text()
 tree.append(x)
(D/'INVENTORY.json').write_text(json.dumps(entries,indent=2)+'\n');(D/'TREE_INPUT.json').write_text(json.dumps(dict(base_tree_sha=state['base_tree'],tree_elements=tree),ensure_ascii=True)+'\n');(D/'LARGE_BLOBS.json').write_text(json.dumps(large,indent=2)+'\n');print(json.dumps(dict(entries=len(entries),large=[dict(path=e['path'],bytes=e['pin']['bytes'],binary=e['binary']) for e in large],manifest=pin((D/'MANIFEST.json').read_bytes()),tree_chars=(D/'TREE_INPUT.json').stat().st_size)))
