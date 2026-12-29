#!/usr/bin/env python3
"""Restore the exact existing tools artifact and verify the official file universe."""
from pathlib import Path
import hashlib,json,os,shutil,stat,subprocess,sys
from io_exact import artifact_zip,blob,extract_artifact_texts,exact,normal,pin,write_new
D=Path(__file__).resolve().parent
policy=json.loads((D/'activation_policy.json').read_bytes())
W=Path(policy['workspace']);H=Path(policy['custody_root']);C=json.loads((W/'controls/config.json').read_bytes())
download=H/'runtime_download';download.mkdir()
archive=artifact_zip(policy['runtime_artifact'],H/'artifacts')
extract_artifact_texts(archive,download,['export_receipt.json','runtime_manifest.json','runtime.tar.gz'])
env=dict(os.environ);env['P196_RUNTIME_DOWNLOAD']=str(download);env['P196_HOSTED_RUNTIME_RESTORE']=str(H/'runtime_restoration')
try:
 subprocess.run([sys.executable,'-B',str(D/'runtime_artifact_restore.py')],env=env,check=True)
finally:
 for name,path in [('runtime_restoration.json',H/'runtime_restoration/evidence/runtime.json'),('original_export_receipt.json',download/'export_receipt.json'),('original_runtime_manifest.json',download/'runtime_manifest.json')]:
  if path.is_file():write_new(W/'input/runtime_artifact_evidence'/name,path.read_bytes())
old=H/'runtime_restoration/tools/runtime'
assert json.loads((H/'runtime_restoration/evidence/runtime.json').read_bytes())['status']=='PASSED'
manifest_raw=blob(policy['official_manifest'],H/'blobs');manifest=json.loads(manifest_raw)
rt=Path(C['runtime_paths']['root']);official=Path(C['runtime_paths']['official_root']);checker_root=rt/'checker_recovery/checker_git'
assert not rt.exists()
official.parent.mkdir(parents=True);checker_root.parent.mkdir(parents=True)
shutil.copytree(old/'toolchain',official,symlinks=True)
shutil.copytree(old/'checker',checker_root,symlinks=True)
wanted={x['path']:x for x in manifest['files']}
assert len(wanted)==len(manifest['files'])==4617
observed={p.relative_to(official).as_posix() for p in official.rglob('*') if p.is_file() or p.is_symlink()}
assert observed==set(wanted),'Official runtime file universe differs'
checked=[]
for name,row in wanted.items():
 p=official/name
 if row['type']=='symlink':
  assert p.is_symlink() and os.readlink(p)==row['target'];p.resolve(strict=True).relative_to(official.resolve())
 else:
  assert row['type']=='file' and p.is_file() and not p.is_symlink() and p.stat().st_size==row['bytes'] and stat.S_IMODE(p.stat().st_mode)==row['mode']
  h=hashlib.sha256()
  with p.open('rb') as f:
   for b in iter(lambda:f.read(1048576),b''):h.update(b)
  assert h.hexdigest()==row['sha256'],name
 checked.append(name)
compiler=Path(C['runtime_paths']['compiler']);checker=Path(C['runtime_paths']['checker'])
assert compiler.stat().st_size==8880 and checker.stat().st_size==154840392
assert pin(compiler.read_bytes())['sha256']==C['runtime']['compiler_sha256']
assert pin(checker.read_bytes())['sha256']==C['runtime']['checker_sha256']
write_new(rt/'official/runtime_manifest.json',manifest_raw)
record=dict(schema='p196.two-independent.hosted-runtime-restoration.v1',status='EXACT_TOOLS_AND_4617_OFFICIAL_ENTRIES',artifact=policy['runtime_artifact'],original_restore_receipt=pin((H/'runtime_restoration/evidence/runtime.json').read_bytes()),official_manifest=pin(manifest_raw),verified_entries=len(checked),compiler_path=str(compiler),checker_path=str(checker),compiler_sha256=C['runtime']['compiler_sha256'],checker_sha256=C['runtime']['checker_sha256'],tool_executions=0,tool_builds=0,accepted_provider_compilations=0,accepted_provider_replays=0)
(W/'input/hosted_runtime_restoration.json').write_text(json.dumps(record,indent=2)+'\n')
readiness=dict(status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=C['runtime_manifest']['sha256'],compiler_sha256=C['runtime']['compiler_sha256'],checker_sha256=C['runtime']['checker_sha256'],actual_restoration=pin((W/'input/hosted_runtime_restoration.json').read_bytes()),original_equivalence_receipt=C['runtime_report'],native_calls=0,provider_rebuilds=0,provider_replays=0)
(W/'input/runtime_readiness.json').write_text(json.dumps(readiness,indent=2)+'\n')
print(json.dumps({'status':record['status'],'verified_entries':len(checked),'native_actions':0}))
