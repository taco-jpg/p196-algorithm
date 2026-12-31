#!/usr/bin/env python3
"""Restore the frozen pair's exact inputs locally; never execute a proof tool."""
from pathlib import Path,PurePosixPath
import ast,hashlib,json,os,shutil,stat
available_cpus=sorted(os.sched_getaffinity(0));assert 6 in available_cpus and 7 in available_cpus
os.sched_setaffinity(0,{6})
D=Path('/workspace/library-files/p196-root114-local-pair-recovery-5c8c105226cc')
P=D/'repository/research/checkpoints/direct196-5c8c/root113-hosted-pair-v2'
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def exact(b,p):assert pin(b)=={k:p[k] for k in ('bytes','sha256','git_blob')}
def rel(n):
 p=PurePosixPath(n);assert n and not p.is_absolute() and '..' not in p.parts and '\\' not in n
 return n
def put(p,b):
 p=Path(p);assert not p.is_symlink()
 for parent in p.parents:assert not parent.is_symlink()
 if p.exists():assert p.is_file() and p.read_bytes()==b;return
 p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
policy_raw=(P/'hosted/activation_policy.json').read_bytes()
assert hashlib.sha256(policy_raw).hexdigest()=='536bc88618f487db7f39e69d4b33011deb80c05c08f5e987e5a5d935048e7125'
policy=json.loads(policy_raw)
for name,row in policy['repository_files'].items():
 b=(P/rel(name)).read_bytes()
 if name!='hosted/activation_policy.json':exact(b,row)
 if name.endswith('.py'):ast.parse(b.decode(),filename=name)
W=Path(policy['workspace']);H=Path(policy['custody_root'])
assert W.is_dir() and H.is_dir() and not (W/'stage').exists()
assert not (W/'controls/manifest.json').exists()
cache=D/'blob_cache'
for sha,text in json.loads((D/'metadata_from_connector.json').read_bytes()).items():
 b=text.encode();assert pin(b)['git_blob']==sha;put(cache/sha,b)
expected=json.loads((D/'metadata_expected.json').read_bytes())
for row in expected:exact((cache/row['git_blob']).read_bytes(),row)
W.mkdir(parents=True,mode=0o700,exist_ok=True);H.mkdir(parents=True,mode=0o700,exist_ok=True)
mraw=(P/'hosted/payload_manifest.json').read_bytes();exact(mraw,policy['payload_manifest']);manifest=json.loads(mraw);assert manifest['schema']==1
context=[]
for row in manifest['entries']:
 assert row['path'].startswith(policy['packet_path']+'/')
 name=row['path'][len(policy['packet_path'])+1:];b=(P/rel(name)).read_bytes()
 wanted=dict(bytes=row['bytes'],sha256=row['sha256'],git_blob=row['git_blob_sha1']);exact(b,wanted)
 put(W/rel(row['staged_relative_path']),b);context.append(dict(relative_path=row['staged_relative_path'],**wanted))
for row in manifest['original_referenced_files']:
 b=(cache/row['git_blob']).read_bytes();exact(b,row);put(W/rel(row['relative_path']),b);context.append(row)
for name,row in policy['repository_files'].items():
 if name.startswith('hosted/'):put(W/rel(name),(P/name).read_bytes())
inventory_raw=(P/'hosted/metadata_inventory.json').read_bytes();exact(inventory_raw,policy['metadata_inventory']);inventory=json.loads(inventory_raw)
assert [x['root'] for x in inventory['roots']]==policy['immutable_metadata_roots']
historical=[]
for root in inventory['roots']:
 base=Path(root['root']);base.relative_to('/workspace/library-files')
 for row in root['files']:
  b=(cache/row['git_blob']).read_bytes();exact(b,row);put(base/rel(row['relative_path']),b);historical.append(dict(root=str(base),**row))
C=json.loads((W/'controls/config.json').read_bytes());providers=json.loads((W/'input/providers.json').read_bytes())
provider_report=json.loads((D/'library_provider_recovery.json').read_bytes())
assert provider_report['status']=='RESTORED_EXACT124' and provider_report['restored_pair_count']==124 and not provider_report['missing']
verified={r['module']:r for r in provider_report['pairs']}
assert set(verified)==set(providers['providers']) and len(verified)==124
copied=[]
for module,row in providers['providers'].items():
 assert verified[module]['selected_record']==row
 for kind,folder,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
  source=Path(verified[module][kind]['path']);assert source.is_file() and not source.is_symlink()
  b=source.read_bytes();exact(b,row[kind])
  target=H/'providers'/folder/(module.replace('.','/')+suffix);put(target,b)
  original=Path(row[kind]['path']);original.relative_to('/workspace/library-files');put(original,b)
  copied.append(dict(module=module,kind=kind,custody_read=str(source),restored_path=str(target),original_alias=str(original),**pin(b)))
rt=Path(C['runtime_paths']['root']);official=Path(C['runtime_paths']['official_root']);checker_root=rt/'checker_recovery/checker_git'
assert official.is_dir() and checker_root.is_dir()
official.parent.mkdir(parents=True,exist_ok=True);checker_root.parent.mkdir(parents=True,exist_ok=True)
shared=Path('/workspace/shared/p196-d13-recovery637/runtime')
# The completed copy phase is retained. The complete file universe and all bytes are rechecked below.
manifest_raw=(Path('/workspace/library-files/p196-root114-host-recovery-inventory-5c8c105226cc')/'official_runtime_manifest.json').read_bytes()
exact(manifest_raw,policy['official_manifest']);runtime=json.loads(manifest_raw);wanted={r['path']:r for r in runtime['files']};assert len(wanted)==4617
actual={p.relative_to(official).as_posix() for p in official.rglob('*') if p.is_file() or p.is_symlink()};assert actual==set(wanted)
for name,row in wanted.items():
 q=official/name
 if row['type']=='symlink':
  assert q.is_symlink() and os.readlink(q)==row['target'];q.resolve(strict=True).relative_to(official.resolve())
 else:
  assert row['type']=='file' and q.is_file() and not q.is_symlink()
  assert q.stat().st_size==row['bytes'] and stat.S_IMODE(q.stat().st_mode)==row['mode']
  digest=hashlib.sha256()
  with q.open('rb') as f:
   while b:=f.read(1048576):digest.update(b)
  assert digest.hexdigest()==row['sha256'],name
put(rt/'official/runtime_manifest.json',manifest_raw)
L=Path(C['runtime_paths']['compiler']);K=Path(C['runtime_paths']['checker'])
assert pin(L.read_bytes())['sha256']==C['runtime']['compiler_sha256'] and L.stat().st_size==8880
assert pin(K.read_bytes())['sha256']==C['runtime']['checker_sha256'] and K.stat().st_size==154840392
cpus=available_cpus;assert 7 in cpus
cpu=dict(schema='p196.hosted.single-cpu-location.v1',available_cpus=cpus,selected_cpu=7,cpu_count=1,original_host_cpu=7,location_delta_only=True,gate_limits_unchanged=True,actual_route='LOCAL_RESTORED_HOST_NOT_GITHUB_ACTIONS')
put(W/'input/hosted_cpu.json',(json.dumps(cpu,indent=2)+'\n').encode())
record=dict(schema='p196.two-independent.actual-local-restoration.v1',status='EXACT124_AND4617_LOCAL_INTAKE_NO_NATIVE',frozen_capsule='431265813904119992ed94c9d0cf5691f7927d10',policy=pin(policy_raw),local_route_authorized_by_root=True,hosted_workflow_activated=False,github_event_claimed=False,unknown8810='HOST_LOSS_UNKNOWN_NOT_ACCESSED',context_files=len(context),historical_metadata_files=len(historical),selected_provider_pairs=124,provider_rows=copied,runtime_entries=4617,official_manifest=pin(manifest_raw),compiler=pin(L.read_bytes()),checker=pin(K.read_bytes()),runtime_origin='Current shared runtime, fully checked against the exact official manifest and executable hashes; no claimed download of tools artifact17786433755',library_archives=provider_report['archives'],original_gate_blocks_and_sources_unchanged=True,native_actions=0,provider_compilations=0,provider_replays=0,ref_mutations=0)
put(W/'input/local_restoration_addendum.json',(json.dumps(record,indent=2)+'\n').encode())
put(W/'input/library_provider_recovery.json',(D/'library_provider_recovery.json').read_bytes())
put(W/'input/runtime_local_check.json',(Path('/workspace/library-files/p196-root114-host-recovery-inventory-5c8c105226cc')/'runtime_check.json').read_bytes())
put(W/'input/runtime_readiness.json',(json.dumps(dict(status='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION',manifest_sha256=C['runtime_manifest']['sha256'],compiler_sha256=C['runtime']['compiler_sha256'],checker_sha256=C['runtime']['checker_sha256'],actual_local_restoration=pin((W/'input/local_restoration_addendum.json').read_bytes()),original_equivalence_receipt=C['runtime_report'],native_calls=0,provider_rebuilds=0,provider_replays=0),indent=2)+'\n').encode())
put(D/'local_intake_result.json',(json.dumps(dict(status=record['status'],workspace=str(W),custody=str(H),context_files=len(context),historical_metadata_files=len(historical),provider_pairs=124,runtime_entries=4617,addendum=pin((W/'input/local_restoration_addendum.json').read_bytes()),native_actions=0),indent=2)+'\n').encode())
print((D/'local_intake_result.json').read_text())
