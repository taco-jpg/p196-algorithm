#!/usr/bin/env python3
"""Copy exactly the official Lean .olean inventory to a private RAM search root."""
from pathlib import Path
import hashlib,json,os,stat,time
X=Path(__file__).resolve().parent
O=Path('/workspace/library-files/p196-root94-runtime-recovery-5c8c105226cc/official')
R=O/'lean-4.19.0-linux'
D=Path('/dev/shm/p196-root131-official-lean-library-5c8c105226cc')
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
b=(O/'runtime_manifest.json').read_bytes();mp=pin(b)
assert mp==dict(bytes=998707,sha256='0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283',git_blob='d392341c9f9b15cef158bac0b339345a934ddbd8')
M=json.loads(b);rows=[p for p in M['files'] if p['type']=='file' and p['path'].endswith('.olean')]
assert len(rows)==1471 and sum(p['bytes'] for p in rows)==1061238608
assert os.sched_getaffinity(0)=={6} and not D.exists()
assert any(l.split()[4]=='/dev/shm' and l.split(' - ')[1].split()[0]=='tmpfs' for l in Path('/proc/self/mountinfo').read_text().splitlines())
free=os.statvfs('/dev/shm');assert free.f_bavail*free.f_frsize>sum(p['bytes'] for p in rows)+268435456
D.mkdir(mode=0o700);start=time.monotonic();out=[]
for p in rows:
 rel=Path(p['path']);assert not rel.is_absolute() and '..' not in rel.parts and str(rel).startswith('lib/lean/')
 src=R/rel;dst=D/rel;assert src.is_file() and not src.is_symlink()
 before=time.monotonic();v=src.read_bytes();read_seconds=time.monotonic()-before
 assert len(v)==p['bytes'] and hashlib.sha256(v).hexdigest()==p['sha256']
 dst.parent.mkdir(parents=True,exist_ok=True);assert not dst.exists();before=time.monotonic();dst.write_bytes(v);os.chmod(dst,p['mode']);write_seconds=time.monotonic()-before
 back=dst.read_bytes();assert back==v
 out.append(dict(relative_path=p['path'],source_path=str(src),ram_path=str(dst),**pin(v),source_read_seconds=read_seconds,ram_write_seconds=write_seconds,whole_copy_readback=True))
assert sorted(str(p.relative_to(D)) for p in D.rglob('*') if p.is_file())==sorted(p['path'] for p in rows)
assert not any(p.is_symlink() for p in D.rglob('*')) and stat.S_IMODE(D.stat().st_mode)==0o700 and D.stat().st_uid==os.getuid()
report=dict(schema='p196.official-lean-runtime-olean-ram-copy.v1',status='EXACT_OFFICIAL1471_OLEAN_RAM_COPY',source_root=str(R),ram_root=str(D),lean_path_entry=str(D/'lib/lean'),official_manifest=dict(path=str(O/'runtime_manifest.json'),**mp),files=out,file_count=1471,total_bytes=1061238608,seconds=time.monotonic()-start,compiler_checker_paths_and_bytes_unchanged=True,source_audit_provider_bytes_unchanged=True,limits_unchanged=dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),purpose='EXPLICIT_IMPORT_LOCATION_EXPERIMENT_AFTER_ORIGINAL6697_TIMEOUT',causal_claim='NO_ESTABLISHED_TIMEOUT_CAUSE',native_actions=0,accepted_provider_replays=0)
v=(json.dumps(report,indent=2)+'\n').encode();(X/'restoration.json').write_bytes(v);(X/'runtime_manifest.json').write_bytes(b)
print(json.dumps(dict(status=report['status'],report=pin(v),files=1471,bytes=1061238608,seconds=report['seconds'],native_actions=0)))
