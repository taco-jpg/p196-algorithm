from pathlib import Path
import json,hashlib,zipfile,datetime
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/fourth_original_archive';D.mkdir(exist_ok=True)
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
entries={};records=[]
def add(name,path):
 b=path.read_bytes();assert name not in entries;entries[name]=b
def target_files(label,d,module):
 target=d/'work'/module.replace('.','/')
 for ext in ['.lean','.olean','.ilean','.trace']:
  p=target.with_suffix(ext)
  if p.exists():add(label+'/work/'+p.relative_to(d/'work').as_posix(),p)
def run(label,relative):
 d=R/'research_cache'/relative
 if (d/'RESULT.json').exists():
  r=json.loads((d/'RESULT.json').read_text());records.append(dict(label=label,result=r))
  for p in sorted(d.rglob('*')):
   if p.is_file() and 'work' not in p.relative_to(d).parts:add(label+'/'+p.relative_to(d).as_posix(),p)
  target_files(label,d,r['module'])
 else:
  a=json.loads((d/'ACTIVATION.json').read_text());observed=[]
  for phase in ['compile','replay']:
   x=json.loads((d/'evidence'/f'{phase}.json').read_text());assert x['exit_code']==0;observed.append(x)
  assert len({x['object_sha256'] for x in observed})==1
  records.append(dict(label=label,result=dict(module=a['module'],status='COMPILE_REPLAY_PASS_FULL_AUDIT_ACTIVE',native_processes_started=3,completed_native_processes=2,active_native_processes=1,stages=observed,qualification='Snapshot contains only completed compile/replay receipts. No completion or success of the active imported audit is claimed.')))
  for n in ['ACTIVATION.json','ENDPOINTS.json','ImportedAudit.lean','evidence/compile.json','evidence/compile.log','evidence/replay.json','evidence/replay.log','evidence/dependency-reuse.json']:add(label+'/'+n,d/n)
  target_files(label,d,a['module'])
for label,relative in [('odd_eight_return_attempt1','odd_eight_following_native/attempt1'),('eleven_return_repaired_attempt2','seven_eleven_return_native/attempt2'),('actual_paired_exit_attempt1_failure','actual_mirrored_paired_exit_native/attempt1'),('actual_paired_exit_repaired_attempt2','actual_mirrored_paired_exit_native/attempt2'),('eleven_finite_corridor_attempt1','seven_eleven_finite_corridor_native/attempt1')]:run(label,relative)
rest=R/'research_cache/paired_terminal_restore'
for n in ['RESTORATION.json','ACCEPTED_RECORDS.json']:add('accepted_paired_terminal_restore/'+n,rest/n)
for p in sorted((rest/'work').rglob('*')):
 if p.is_file():add('accepted_paired_terminal_restore/work/'+p.relative_to(rest/'work').as_posix(),p)
for n in ['run_bound_local_original.py','prepare_leaf_original.py','prepare_leaf_original_flexible_paths.py','archive_fourth_originals.py','finalize_paired_terminal_restore.py']:add('recovery/'+n,R/'recovery'/n)
for folder in ['continuation232','actual_paired_r1_source']:add('publication/'+folder+'/PUBLISHED.json',R/'recovery'/folder/'PUBLISHED.json')
manifest=dict(schema='p196-paired-terminal-base-one-originals-archive-v1',status='EXACT_ORIGINALS_WITH_EXPLICIT_ACTIVE_AUDIT_SNAPSHOTS',snapshot_host_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),p196_status='UNDECIDED',records=records,files={n:P(b) for n,b in sorted(entries.items())},qualification='Old dependency bodies remain in exact prior custody; copy/reuse receipts bind them. Restored accepted terminal source/object bytes are included. A pending audit snapshot is not an admitted theorem or completed original.')
mb=(json.dumps(manifest,indent=2)+'\n').encode();entries['MANIFEST.json']=mb
name='P196_Paired_Terminal_and_Base_One_Continuation_Originals_2026-12-24.zip';p=D/name;assert not p.exists()
with zipfile.ZipFile(p,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for n,b in sorted(entries.items()):
  zi=zipfile.ZipInfo(n,(2026,12,24,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;zi.external_attr=0o100644<<16;z.writestr(zi,b)
with zipfile.ZipFile(p) as z:
 assert z.testzip() is None and set(z.namelist())==set(entries)
 for n,b in entries.items():assert z.read(n)==b,n
receipt=dict(filename=name,local_path=str(p),**P(p.read_bytes()),entries=len(entries),manifest=P(mb),original_runs=[dict(label=x['label'],module=x['result']['module'],status=x['result']['status']) for x in records],validation='Every member CRC and whole-byte readback exact. Sealed archive will not be rewritten after later audits complete.')
(D/'ARCHIVE_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
