from pathlib import Path
import os, stat, hashlib, json, subprocess

ROOT = Path('/workspace/scratch/ab208c869d0b')
OUT = ROOT / 'recovery/IMMUTABLE_OLEAN_HARDLINK_RECLAMATION_1.json'
assert not OUT.exists()
paths = []
for base in ('original_artifacts', 'research_cache'):
    result = subprocess.run(['rg', '--files', '--hidden', '-g', '*.olean', base], cwd=ROOT, check=True, text=True, capture_output=True)
    paths.extend(ROOT / p for p in result.stdout.splitlines())
paths.sort(key=lambda p: (not str(p.relative_to(ROOT)).startswith('original_artifacts/'), str(p)))
def digest(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for block in iter(lambda: f.read(1048576), b''):
            h.update(block)
    return h.hexdigest()
def signature(s):
    return (s.st_dev, s.st_ino, s.st_size, s.st_mode, s.st_uid, s.st_gid, s.st_mtime_ns)
before = os.statvfs(ROOT)
groups = {}
operations = []
preserved = []
original_inodes = {}
for p in paths:
    s = p.lstat()
    if not stat.S_ISREG(s.st_mode) or s.st_size == 0:
        continue
    original_inodes[(s.st_dev, s.st_ino)] = s.st_blocks * 512
    h = digest(p)
    assert signature(p.lstat()) == signature(s), ('changed during inventory', str(p))
    key = (s.st_dev, s.st_size, s.st_mode, s.st_uid, s.st_gid, h)
    if key not in groups:
        groups[key] = (p, s)
        continue
    canonical, cs = groups[key]
    if (s.st_dev, s.st_ino) == (cs.st_dev, cs.st_ino):
        continue
    if str(p.relative_to(ROOT)).startswith('original_artifacts/'):
        preserved.append(str(p.relative_to(ROOT)))
        continue
    assert signature(canonical.lstat()) == signature(cs)
    assert signature(p.lstat()) == signature(s)
    assert digest(canonical) == h and digest(p) == h
    temp = p.with_name(p.name + '.hardlink-reclaim-tmp')
    assert not temp.exists()
    os.link(canonical, temp)
    assert digest(temp) == h and temp.stat().st_size == s.st_size
    os.replace(temp, p)
    after = p.lstat()
    assert after.st_ino == cs.st_ino and after.st_dev == cs.st_dev and digest(p) == h
    operations.append(dict(path=str(p.relative_to(ROOT)), canonical=str(canonical.relative_to(ROOT)), bytes=s.st_size, sha256=h, old_inode=s.st_ino, new_inode=after.st_ino, old_mtime_ns=s.st_mtime_ns, current_mtime_ns=after.st_mtime_ns))
current_inodes = {}
for p in paths:
    s = p.lstat()
    if stat.S_ISREG(s.st_mode):
        current_inodes[(s.st_dev, s.st_ino)] = s.st_blocks * 512
after = os.statvfs(ROOT)
report = dict(schema='p196-immutable-olean-hardlink-reclamation-v1', status='PASS_PATHS_AND_BYTES_PRESERVED', scope=['original_artifacts/**/*.olean as unchanged canonical providers', 'research_cache/**/*.olean complete immutable outputs/copies'], native_processes=0, source_changes=0, deleted_paths=0, runtime_changes=0, inspected_paths=len(paths), replaced_duplicate_paths=len(operations), original_unique_allocated_bytes=sum(original_inodes.values()), current_unique_allocated_bytes=sum(current_inodes.values()), exact_reclaimed_allocated_bytes=sum(original_inodes.values())-sum(current_inodes.values()), free_bytes_before=before.f_bavail*before.f_frsize, free_bytes_after=after.f_bavail*after.f_frsize, immutable_original_paths_not_replaced=preserved, operations=operations, limitation='Duplicate paths now share an inode and must remain immutable; every future original uses a fresh attempt directory. Historical mtimes are retained in this receipt. No native verification result is inferred.')
OUT.write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('operations','immutable_original_paths_not_replaced')}))
