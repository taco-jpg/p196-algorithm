import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import time

ROOT = Path('/workspace/scratch/p196-manager365-native-recovery')
WORK = ROOT / 'manager803-runtime-relocation220'
SOURCE = ROOT / 'runtime36'
DEST = Path('/dev/shm/p196-root803-runtime220/runtime36')
OLD = ROOT / 'runtime36-original-before-relocation220'

def save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')

def identity(path):
    h = hashlib.sha256()
    size = 0
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
            size += len(chunk)
    return {'bytes': size, 'sha256': h.hexdigest()}

def inventory(root):
    records = []
    for parent, dirs, files in os.walk(root, followlinks=False):
        for name in sorted(dirs + files):
            p = Path(parent) / name
            s = p.lstat()
            r = {'path': str(p.relative_to(root)), 'mode': stat.S_IMODE(s.st_mode)}
            if stat.S_ISLNK(s.st_mode):
                r.update(kind='symlink', target=os.readlink(p))
            elif stat.S_ISDIR(s.st_mode):
                r.update(kind='directory')
            elif stat.S_ISREG(s.st_mode):
                r.update(kind='file', **identity(p))
            else:
                raise RuntimeError('Unexpected runtime entry: ' + str(p))
            records.append(r)
    return sorted(records, key=lambda r: r['path'])

def free(path):
    s = os.statvfs(path)
    return s.f_bavail * s.f_frsize

assert SOURCE.is_dir() and not SOURCE.is_symlink()
assert not DEST.exists() and not OLD.exists()
assert os.stat(ROOT).st_dev == 65040
assert os.stat('/dev/shm').st_dev == 38
mounts = [line.split() for line in Path('/proc/mounts').read_text().splitlines()]
assert all('noexec' not in r[3].split(',') for r in mounts if r[1] == '/dev/shm')
start = time.time()
before_free = {'workspace': free(ROOT), 'shm': free('/dev/shm')}
before = inventory(SOURCE)
regular_bytes = sum(r['bytes'] for r in before if r['kind'] == 'file')
assert before_free['shm'] > regular_bytes + 256 * 1024 * 1024
save(WORK / 'ORIGINAL_MANIFEST.json', before)
DEST.parent.mkdir(parents=True, exist_ok=True)
shutil.copytree(SOURCE, DEST, symlinks=True, copy_function=shutil.copy2)
copied = inventory(DEST)
assert copied == before, 'Destination differs; original remains intact'
save(WORK / 'COPY_VERIFICATION.json', {'status': 'ALL_ENTRIES_IDENTICAL', 'entries': len(before), 'regular_bytes': regular_bytes, 'destination': str(DEST), 'manifest': identity(WORK / 'ORIGINAL_MANIFEST.json')})
SOURCE.rename(OLD)
try:
    SOURCE.symlink_to(DEST, target_is_directory=True)
    assert inventory(SOURCE) == before
except BaseException:
    if SOURCE.is_symlink():
        SOURCE.unlink()
    OLD.rename(SOURCE)
    raise
pins = json.loads((WORK / 'PINNED_RUNTIME.json').read_text())
for p in pins:
    observed = identity(Path(p['path']))
    assert observed == {'bytes': p['bytes'], 'sha256': p['sha256']}
for r in before:
    if r['kind'] == 'symlink':
        assert (SOURCE / r['path']).exists(), 'Broken retained symlink'
save(WORK / 'PATH_VERIFICATION.json', {'status': 'ORIGINAL_PATHS_AND_PINS_IDENTICAL', 'original_path': str(SOURCE), 'destination': str(DEST), 'runtime_pins': pins, 'entries': len(before), 'native_calls': 0})
# The verified destination retains every original byte and symlink.
shutil.rmtree(OLD)
result = {'schema': 'p196-root803-owned-runtime-storage-relocation220', 'status': 'COMPLETE_EXACT_PATH_PRESERVING_RELOCATION', 'source_path': str(SOURCE), 'destination': str(DEST), 'entries': len(before), 'regular_bytes_copied': regular_bytes, 'free_before': before_free, 'free_after': {'workspace': free(ROOT), 'shm': free('/dev/shm')}, 'elapsed_seconds': time.time() - start, 'manifest': identity(WORK / 'ORIGINAL_MANIFEST.json'), 'runtime_pins': pins, 'ordinary_files_and_modes_equal': True, 'symlink_targets_equal': True, 'original_relative_layout_preserved': True, 'old_duplicate_removed_after_complete_verification': True, 'foreign_files_modified': 0, 'native_calls': 0}
save(WORK / 'RECEIPT.json', result)
print(json.dumps(result))
