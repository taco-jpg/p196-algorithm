#!/usr/bin/env python3
"""Copy existing accepted generated-C companions; no native proof calls."""
from pathlib import Path
import hashlib,json,os,zipfile
root=Path.cwd()
packet=root/'research/checkpoints/serotine10-000-adjacent-20261224/integration/accepted-c-recovery'
plan=json.loads((packet/'plan.json').read_text())
assert (root/'lean/lean-toolchain').read_text().strip()==plan['toolchain']
out=Path(os.environ['RUNNER_TEMP'])/'r17-accepted-c-recovery';out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def bind(module):
 s=module.replace('.','/');source=(root/('lean/'+s+'.lean')).read_bytes();obj=(root/('lean/.lake/build/lib/lean/'+s+'.olean')).read_bytes();trace=(root/('lean/.lake/build/lib/lean/'+s+'.trace')).read_bytes()
 return {'source_sha256':sha(source),'object_sha256':sha(obj),'trace_sha256':sha(trace),'canonical_replay_key':sha(plan['toolchain'].encode()+obj+trace)}
records={};failures=[];archive=out/'existing-c-companions.zip'
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for module,want in plan['modules'].items():
  b=bind(module)
  for key in ['source_sha256','canonical_replay_key']:assert b[key]==want[key],(module,key)
  for key in ['object_sha256','trace_sha256']:
   if key in want:assert b[key]==want[key],(module,key)
  row={**b,'accepted_source_commit':want['accepted_source_commit'],'files':{},'complete':True}
  for suffix in ['.c','.c.hash']:
   name='lean/.lake/build/ir/'+module.replace('.','/')+suffix;p=root/name
   if not p.is_file():row['complete']=False;failures.append(name);continue
   data=p.read_bytes();row['files'][name]={'sha256':sha(data),'bytes':len(data)};z.writestr(name,data)
  records[module]=row
for module,row in records.items():
 for key,value in bind(module).items():assert row[key]==value,(module,key,'changed')
report={'status':'complete' if not failures else 'incomplete','accepted_source_commit':plan['accepted_source_commit'],'accepted_receipt_commit':plan['accepted_receipt_commit'],'accepted_run_id':plan['accepted_run_id'],'recovery_source_commit':os.environ.get('GITHUB_SHA'),'recovery_run_id':os.environ.get('GITHUB_RUN_ID'),'module_count':len(records),'file_count':sum(len(r['files']) for r in records.values()),'records':records,'failures':failures,'archive_sha256':sha(archive.read_bytes()),'archive_bytes':archive.stat().st_size,'native_proof_commands':0,'ledger_modified':False,'main_activation':False}
(out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'modules':len(records),'files':report['file_count'],'archive_sha256':report['archive_sha256'],'native_proof_commands':0}))
if failures:raise SystemExit(1)
