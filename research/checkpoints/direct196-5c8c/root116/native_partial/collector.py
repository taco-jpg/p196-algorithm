#!/usr/bin/env python3
"""Preserve original partial native attempts and exact immutable controls."""
from pathlib import Path
import hashlib,json,zipfile
L=Path('/workspace/library-files');B=L/'p196-research-scratch-5c8c105226cc';E=Path(__file__).resolve().parent
SCOPES=[('fixed3',B/'root115-three-independent-native-v1',L/'p196-root115-three-independent-preparation-5c8c105226cc'),('1510',B/'root115-one-five-ten-native-continuation-v1',L/'p196-root115-one-five-ten-preparation-5c8c105226cc')]
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def jb(x):return (json.dumps(x,indent=2)+'\n').encode()
members={};publication={}
def add(name,b,publish=True):
 assert name not in members or members[name]==b,name
 members[name]=b
 if publish:publication[name]=b
for label,W,D in SCOPES:
 M=json.loads((W/'controls/manifest.json').read_bytes())
 for row in M['files']:
  b=(W/row['relative_path']).read_bytes();assert pin(b)=={k:row[k] for k in ('bytes','sha256','git_blob')},row
  add(label+'/'+row['relative_path'],b,False)
 for rel in ['controls/manifest.json','controls/config.json','path_map.json']:add(label+'/'+rel,(W/rel).read_bytes())
 for p in sorted((W/'stage/attempts').rglob('*')):
  if p.is_file():add(label+'/'+str(p.relative_to(W)),p.read_bytes())
 if (W/'stage/accepted.json').exists():add(label+'/stage/accepted.json',(W/'stage/accepted.json').read_bytes())
 assert not (W/'stage/completion.json').exists(),'No completion inferred for either partial context'
 for rel in ['native_invocation.json','native_terminal.json','remote_capsule.json']:add(label+'/preparation/'+rel,(D/rel).read_bytes())
old=L/'p196-root115-three-independent-partial-evidence-5c8c105226cc'
raw=(old/'raw/P196/Direct196Overflow/BSixEightSevenFourthBound.olean').read_bytes()
assert pin(raw)==dict(bytes=436088,sha256='f2f20f5a8c57f8ffd7a258a225557f4cfc9a1d8a464bdb484751f6224aab593d',git_blob='74d1dc163876e767510edbd8e07bd52f4efc718c')
add('new_raw_objects/P196/Direct196Overflow/BSixEightSevenFourthBound.olean',raw,False)
add('carriers/BSixEightSevenFourthBound.object.json',(old/'BSixEightSevenFourthBound.object.json').read_bytes())
coord=dict(schema='p196.reported-duplicate-startup.v1',source='Parent /root message reporting collected tool session33128',reported_session=33128,reported_exit_code=1,reported_failure="common.py69 check_inputs: RuntimeError('object context differs')",reported_new_native_actions=0,actual_native_receipt_owner=43538,qualification='Parent report, not reconstructed original stdout. No duplicate-startup proof credit. Original43538 receipts remain authoritative.')
add('coordination/reported_duplicate33128.json',jb(coord))
status=dict(schema='p196.partial-native-export.v1',original_fixed3=dict(session=43538,terminal_exit_code=1,accepted=['P196.Direct196Overflow.BSixEightSevenFourthBound'],failed=['P196.Direct196Overflow.BTwoEightNineFourthBound'],not_run=['P196.Direct196Overflow.BOneFiveTenFourthLowerBound'],completion_exists=False,controls_capsule='d1df74f3eb8f7ed7767c36622f0af0b908ea77eb'),later_1510=dict(session=19918,terminal_exit_code=1,status='FAILED_PRESERVED',completed_actions=1,passed_actions=0,completion_exists=False,controls_capsule='9bcfe9dbba7cd2e33afee84bf8535ac071e364bb'),accepted_new_modules=1,accepted_public_assertions=3,accepted_predicate_bodies=0,accepted_required_passes=4,unknown8810='HOST_LOSS_UNKNOWN',new_raw_objects=[dict(module='P196.Direct196Overflow.BSixEightSevenFourthBound',**pin(raw))],duplicate33128='REPORTED_REJECTED_BEFORE_ANY_GATE',native_reexecutions_in_export=0,accepted_provider_rebuilds=0,accepted_provider_replays=0)
add('status.json',jb(status));add('collector.py',Path(__file__).read_bytes())
rows=[dict(relative_path=n,**pin(b)) for n,b in sorted(members.items())]
add('member_manifest.json',jb(dict(schema='p196.archive-members.v1',files=rows)))
archive=E/'partial_native_687_289_1510.zip';assert not archive.exists()
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for name,b in sorted(members.items()):
  q=zipfile.ZipInfo(name,(1980,1,1,0,0,0));q.compress_type=zipfile.ZIP_DEFLATED;q.external_attr=0o100644<<16;z.writestr(q,b)
with zipfile.ZipFile(archive) as z:
 assert z.testzip() is None and set(z.namelist())==set(members)
 for name,b in members.items():assert z.read(name)==b,name
record=dict(schema='p196.verified-archive-export.v1',archive=dict(path=str(archive),**pin(archive.read_bytes())),member_count=len(members),every_member_whole_readback=True,old_provider_objects_included=0,runtime_binaries_included=0,signed_transfer_secrets_included=0,qualification=status)
(E/'export_record.json').write_bytes(jb(record));publication['export_record.json']=jb(record)
entries=[]
for name,b in sorted(publication.items()):
 p=E/'files'/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 entries.append(dict(relative_path=name,archive_path=name+'.txt' if name.endswith('.lean') else name,**pin(b)))
(E/'publication_entries.json').write_bytes(jb(entries));pieces=[]
for git in sorted({x['git_blob'] for x in entries}):
 x=next(x for x in entries if x['git_blob']==git);s=publication[x['relative_path']].decode();parts=[s[i:i+160000] for i in range(0,len(s),160000)] or ['']
 for i,p in enumerate(parts):pieces.append(dict(git_blob=git,part=i,parts=len(parts),body=p))
groups=[];g=[];size=0
for x in pieces:
 n=len(json.dumps(x))
 if g and size+n>240000:groups.append(g);g=[];size=0
 g.append(x);size+=n
if g:groups.append(g)
for i,g in enumerate(groups):(E/f'publish_chunk_{i:02}.json').write_text(json.dumps(g)+'\n')
print(json.dumps({'export':record,'publication_paths':len(entries),'unique_bodies':len({x['git_blob'] for x in entries}),'chunks':len(groups)}))
