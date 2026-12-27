#!/usr/bin/env python3
"""Construct the single authorized additive checkpoint from sealed evidence."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/scratch/ab208c869d0b')
D=R/'recovery/fifth_original_checkpoint'
A=R/'recovery/fifth_original_archive/revision1'
P='reports/research/Direct196Nongrowth/Continuation235FifthOriginalArchive'
CP='research/checkpoints/serotine91-repeat-zero-incoming-and-mirrored-following-20261224/support'
parent='40b505077ce9d853f6635181974812e5f8470a58'
base='d4ffbfbd18767fa2075216a7e07378954ccfb774'
branch='research/serotine91-continuation-1105-20261224'
D.mkdir(exist_ok=True)
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def dump(p,j):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(j,ensure_ascii=False,indent=2)+'\n')
rows={};blobs={}
def add(path,p,expected=None,kind='text'):
 assert path not in rows and not path.startswith(('.github/','docs/'))
 assert path not in ['AGENTS.md','README.md','RESULTS.md']
 b=p.read_bytes();q=pin(b);assert expected is None or expected==q,(path,q,expected)
 rows[path]=dict(path=path,mode='100644',type='blob',sha=q['git_blob'],pin=q,origin=str(p),kind=kind)
 if q['git_blob'] not in blobs:
  item=dict(pin=q,origin=str(p),kind=kind)
  if kind!='new_target_object':item['content']=b.decode('utf-8')
  blobs[q['git_blob']]=item
plan=json.loads((A/'ARCHIVE_PLAN.json').read_text())
assert plan['parent_commit']==parent and plan['parent_tree']==base and plan['accepted_count_unchanged']==235
assert len(plan['records'])==9 and len(plan['target_objects'])==7
for e in plan['entries']:add(P+'/'+e['archive_path'],Path(e['local_path']),e['pin'],e['kind'])
for name in ['ARCHIVE_PLAN.json','MANIFEST.json','ARCHIVE_RECEIPT.json','LIBRARY_RECEIPT.json','BUILDER_DELTA.json']:
 add(P+'/archive_revision1/'+name,A/name)
library=json.loads((A/'LIBRARY_RECEIPT.json').read_text())
assert library['library_result']['structuredContent']['current_version_number']==1
assert library['library_result']['structuredContent']['library_file_id']=='libfile_f882a114329c81919680535e192ad532'
current_sources=[]
late=R/'research_cache/twelve_immediate_selected_r2'
late_packet=json.loads((late/'SOURCE_PACKET.json').read_text())
assert pin((late/'SOURCE_PACKET.json').read_bytes())['git_blob']=='256cdcccdf66cf08e664465f011430edc99e2649'
late_prefix=P+'/late_sources/'+late_packet['module'].split('.')[-1]+'/source-repair-r2'
for name,f in late_packet['files'].items():
 q={k:f[k] for k in ['bytes','sha256','git_blob']}
 add(late_prefix+'/'+name,late/name,q)
for name in ['SOURCE_PACKET.json','REPRODUCTION.json']:
 add(late_prefix+'/'+name,late/name)
if (late/'PUBLICATION_RECEIPTS.json').exists():
 add(late_prefix+'/PUBLICATION_RECEIPTS.json',late/'PUBLICATION_RECEIPTS.json')
add(late_prefix+'/build_twelve_immediate_selected_r2.py',R/'recovery/build_twelve_immediate_selected_r2.py')
for folder in ['odd_five_return','opposite_nine_pair_ancestor','twelve_immediate_selected_r2']:
 d=R/'research_cache'/folder;j=json.loads((d/'SOURCE_PACKET.json').read_text());short=j['module'].split('.')[-1]
 source=d/(short+'.lean.txt')
 add('lean/'+j['module'].replace('.','/')+'.lean',source,j['source'])
 current_sources.append(dict(module=j['module'],source=j['source'],audit=j['audit'],packet=pin((d/'SOURCE_PACKET.json').read_bytes()),full_endpoints=j['full_endpoint_count'],peer_status='PENDING_AT_CHECKPOINT_SEAL',native_status='NOT_RUN_AT_CHECKPOINT_SEAL'))
recovery=dict(schema='p196-support-recovery58-v1',previous_recovery='d25d520cd899e2c1f86c67a0f138853d42592217',parent=parent,base_tree=base,branch=branch,accepted=235,acceptance_credit=0,library=library,archive_manifest=pin((A/'MANIFEST.json').read_bytes()),source_packets=current_sources,original_records=[dict(label=x['label'],module=x['result']['module'],status=x['result']['status'],stages=[{k:s[k] for k in ['stage','status','exit_code','seconds','log_sha256']} for s in x['result']['stages']],new_acceptance=0) for x in plan['records']],independent_reviews=plan['independent_reviews'],root_replay_reported='Root reported whole four-original batch replay exact, 2485 checks plus 56 findings; this checkpoint does not claim a new Support replay.',active_originals_excluded=plan['excluded_active_originals'],native_execution=0,provider_original_acquisition=0,old_accepted_binary_reads=0,authorization='One additive sole-parent nonforce CAS on the paused research branch, after exact delta notification to Root; no main, workflow or acceptance-ledger mutation.')
dump(D/'RECOVERY58.json',recovery);add(CP+'/RECOVERY58.json',D/'RECOVERY58.json')
manifest=dict(schema='p196-fifth-original-additive-checkpoint-v1',parent=parent,base_tree=base,branch=branch,accepted_before=235,accepted_after=235,acceptance_credit=0,archive_library=library,archive_manifest=pin((A/'MANIFEST.json').read_bytes()),all_previous_state_and_acceptance_bytes_unchanged=True,no_workflow_or_main_change=True,old_accepted_binary_reads=0,new_target_objects=plan['target_objects'],current_sources=current_sources,entries=[{k:v[k] for k in ['path','mode','type','pin','origin','kind']} for v in rows.values()])
dump(D/'CHECKPOINT_MANIFEST.json',manifest);add(P+'/CHECKPOINT_MANIFEST.json',D/'CHECKPOINT_MANIFEST.json')
add(P+'/build_checkpoint.py',Path(__file__))
inventory=[{k:v[k] for k in ['path','mode','type','pin','origin','kind']} for v in rows.values()]
tree=dict(parent=parent,base_tree=base,branch=branch,tree_elements=[{k:v[k] for k in ['path','mode','type','sha']} for v in rows.values()],inventory=inventory)
dump(D/'TREE_INPUT.json',tree)
texts=[v for v in blobs.values() if 'content' in v]
batches=[];batch=[];size=0
for b in texts:
 n=len(b['content'].encode())
 if batch and size+n>1200000:batches.append(batch);batch=[];size=0
 batch.append(b);size+=n
if batch:batches.append(batch)
batch_index=[]
for i,batch in enumerate(batches):
 elems=[dict(path=b['pin']['git_blob'],mode='100644',type='blob',content=b['content']) for b in batch]
 body=b''.join(b'100644 '+e['path'].encode()+b'\0'+bytes.fromhex(e['path']) for e in sorted(elems,key=lambda e:e['path']))
 expected=hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
 j=dict(index=i,expected_tree=expected,tree_elements=elems,pins={b['pin']['git_blob']:b['pin'] for b in batch})
 p=D/'text_batches'/f'{i:02d}.json';dump(p,j)
 batch_index.append(dict(index=i,path=str(p),pin=pin(p.read_bytes()),entries=len(elems),expected_tree=expected))
binaries=[dict(**b['pin'],local_path=b['origin']) for b in blobs.values() if b['kind']=='new_target_object']
assert len(binaries)==7
dump(D/'BINARY_INPUTS.json',binaries);dump(D/'TEXT_BATCH_INDEX.json',batch_index)
meta=dict(tree_input=pin((D/'TREE_INPUT.json').read_bytes()),entry_count=len(rows),unique_blobs=len(blobs),text_batches=len(batches),binary_objects=len(binaries),total_text_bytes=sum(b['pin']['bytes'] for b in texts),library_file_id=library['library_result']['structuredContent']['library_file_id'],library_version=1,manifest=pin((D/'CHECKPOINT_MANIFEST.json').read_bytes()),recovery=pin((D/'RECOVERY58.json').read_bytes()),accepted_unchanged=235)
dump(D/'BUILD_META.json',meta);print(json.dumps(meta))
