#!/usr/bin/env python3
"""Preserve actual new evidence, including incomplete runs, without replay or inference."""
from pathlib import Path
import hashlib,json,os,shutil,sys,zipfile
from io_exact import pin,relative
D=Path(__file__).resolve().parent;p=json.loads((D/'activation_policy.json').read_bytes())
W=Path(p['workspace']);R=Path(p['ram_stage'])
E=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-export';E.mkdir(exist_ok=False)
files=[];archive=E/'two_independent_actual_evidence.zip'
with zipfile.ZipFile(archive,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
 if W.exists():
  for q in sorted(W.rglob('*')):
   if q.is_file() and not q.is_symlink() and '__pycache__' not in q.parts:
    rel='context/'+q.relative_to(W).as_posix();b=q.read_bytes();z.writestr(rel,b);files.append(dict(path=rel,**pin(b)))
 for module in p['new_targets']:
  q=R/'lib'/Path(module.replace('.','/')+'.olean')
  if q.exists():
   assert q.is_file() and not q.is_symlink()
   rel='new_raw_objects/'+module.replace('.','/')+'.olean';b=q.read_bytes();z.writestr(rel,b);files.append(dict(path=rel,**pin(b),qualification='ACTUAL_NEW_OBJECT_BYTES; ACCEPTANCE_REQUIRES_ALL_FOUR_RECORDED_PASSES'))
 guard=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-activation/guard.json'
 if guard.exists():
  b=guard.read_bytes();z.writestr('activation/guard.json',b);files.append(dict(path='activation/guard.json',**pin(b)))
 summary=dict(schema='p196.two-independent.actual-evidence-summary.v1',run_id=os.environ.get('GITHUB_RUN_ID'),run_attempt=os.environ.get('GITHUB_RUN_ATTEMPT'),repository_commit=os.environ.get('GITHUB_SHA'),targets=p['new_targets'],unrelated_run_8810='HOST_LOSS_UNKNOWN_NOT_ACCESSED',provider_compilations=0,provider_replays=0,acceptance_not_inferred_from_object_existence=True)
 for name in ['accepted.json','completion.json']:
  q=W/'stage'/name;summary[name]=json.loads(q.read_bytes()) if q.is_file() else None
 b=(json.dumps(summary,indent=2)+'\n').encode();z.writestr('summary.json',b);files.append(dict(path='summary.json',**pin(b)))
manifest=dict(schema='p196.two-independent.actual-members.v1',files=files,member_count=len(files))
(E/'members.json').write_text(json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(archive) as z:
 assert len(z.infolist())==len(files) and z.testzip() is None
 for row in files:assert pin(z.read(row['path']))=={k:row[k] for k in ('bytes','sha256','git_blob')}
record=dict(schema='p196.two-independent.actual-export.v1',archive=pin(archive.read_bytes()),members=pin((E/'members.json').read_bytes()),member_count=len(files),native_invocations_by_exporter=0,provider_objects_duplicated_in_archive=0,runtime_binaries_duplicated_in_archive=0,unknown8810_untouched=True)
(E/'export_record.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
