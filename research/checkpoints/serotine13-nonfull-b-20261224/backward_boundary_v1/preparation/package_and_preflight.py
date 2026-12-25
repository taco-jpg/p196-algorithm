#!/usr/bin/env python3
"""Package exact held sources and run only the source-validation route."""
import gzip,hashlib,io,json,os,subprocess,sys,tarfile,time
from datetime import datetime,timezone
from pathlib import Path,PurePosixPath
root=Path(__file__).resolve().parent.parent
gate=root/'gate';ci=root/'ci';ci.mkdir(exist_ok=True)
sha=lambda data:hashlib.sha256(data).hexdigest()
pins=json.loads((gate/'pins.json').read_bytes())
actual={str(f.relative_to(gate)):f for f in gate.rglob('*') if f.is_file()}
assert set(actual)==set(pins['prepared_files'])|{'pins.json'}
assert all(not f.is_symlink() for f in actual.values())
files=[]
for name,path in sorted(actual.items()):
 raw=path.read_bytes()
 if name!='pins.json':assert sha(raw)==pins['prepared_files'][name],name
 files.append({'path':name,'sha256':sha(raw),'bytes':len(raw)})
manifest={'schema':'p196-r13-backward-boundary-held-packet-v1','status':'PREPARATION_HOLD_NATIVE_NOT_RUN',
 'module_count':15,'public_endpoints':35,'accepted_dependencies':186,'files':files}
manifest_raw=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode()
(ci/'MANIFEST.json').write_bytes(manifest_raw)
archive=root/'packet.tar.gz'
assert not archive.exists()
with archive.open('wb') as output:
 with gzip.GzipFile(filename='',mode='wb',fileobj=output,mtime=0) as compressed:
  with tarfile.open(fileobj=compressed,mode='w') as tar:
   for row in files+[{'path':'MANIFEST.json','bytes':len(manifest_raw)}]:
    raw=manifest_raw if row['path']=='MANIFEST.json' else actual[row['path']].read_bytes()
    info=tarfile.TarInfo(row['path']);info.size=len(raw);info.mode=0o644;info.mtime=0
    tar.addfile(info,io.BytesIO(raw))
materialized=root/'archive_packet';assert not materialized.exists();materialized.mkdir()
with tarfile.open(archive,'r:gz') as tar:
 members=tar.getmembers();assert len(members)==len({m.name for m in members})
 assert {m.name for m in members}==set(actual)|{'MANIFEST.json'}
 for member in members:
  p=PurePosixPath(member.name)
  assert member.isfile() and not p.is_absolute() and '..' not in p.parts and '\\' not in member.name
  stream=tar.extractfile(member);assert stream is not None
  raw=stream.read();target=materialized/Path(*p.parts);target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw)
for row in files:
 raw=(materialized/row['path']).read_bytes();assert len(raw)==row['bytes'] and sha(raw)==row['sha256']
assert (materialized/'MANIFEST.json').read_bytes()==manifest_raw
template=(root.parent/'nonfull_b_sharp_continuation_release_v2/ci/serotine13-sharp-continuation-v2.yml').read_text()
workflow=template.replace('Serotine13 remaining sharp width and control interfaces','Serotine13 backward history and empty suffix interfaces')
workflow=workflow.replace('sharp_continuation_v2','backward_boundary_v1').replace('sharp-continuation-v2','backward-boundary-v1')
workflow=workflow.replace('Verify eleven remaining modules 和 48 public endpoints','Verify fifteen new modules 和 35 public endpoints')
replacements={'9575e7c1d41f1947762e905be2bd0a405e0264d08a303c60f16c1d27e564dda7':sha(archive.read_bytes()),
 '8484505a1f040238a0eff00d890c15b941ef79be4e299cf17253b0390123f89c':sha(manifest_raw),'970061':str(archive.stat().st_size)}
for old,new in replacements.items():
 assert workflow.count(old)==1,(old,workflow.count(old));workflow=workflow.replace(old,new)
(ci/'serotine13-backward-boundary-v1.yml').write_text(workflow)
record={'status':'EXACT_HELD_ARCHIVE_MATERIALIZED','archive_sha256':sha(archive.read_bytes()),
 'archive_bytes':archive.stat().st_size,'manifest_sha256':sha(manifest_raw),'archive_members':len(members),
 'prepared_files':len(pins['prepared_files']),'pins_sha256':sha((gate/'pins.json').read_bytes()),
 'workflow_sha256':sha(workflow.encode()),'proof_native_processes':0}
(ci/'package_receipt.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
command=[sys.executable,'-B',str(materialized/'runner.py'),'--pins',str(materialized/'pins.json'),
 '--work',str(root/'archive_preflight_work'),'--output',str(ci/'archive_preflight'),'--validate-only']
start=datetime.now(timezone.utc).isoformat();t=time.monotonic();env=os.environ.copy();env['PYTHONDONTWRITEBYTECODE']='1'
process=subprocess.run(command,cwd=materialized,env=env,capture_output=True)
(ci/'archive_preflight.stdout').write_bytes(process.stdout);(ci/'archive_preflight.stderr').write_bytes(process.stderr)
execution={'command':command,'cwd':str(materialized),'started_at_utc':start,
 'finished_at_utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-t,'exit':process.returncode,
 'stdout_sha256':sha(process.stdout),'stderr_sha256':sha(process.stderr),'proof_native_processes':0}
(ci/'archive_preflight_execution.json').write_text(json.dumps(execution,indent=2,sort_keys=True)+'\n')
print(json.dumps(record));print(json.dumps(execution));print(process.stdout.decode());print(process.stderr.decode())
if process.returncode:raise SystemExit(process.returncode)
r=json.loads((ci/'archive_preflight/receipt.json').read_bytes())
assert r['native_processes_started']==0 and r['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE'
assert r['exact_transitive_dependency_count']==186 and r['audited_declaration_count']==35
