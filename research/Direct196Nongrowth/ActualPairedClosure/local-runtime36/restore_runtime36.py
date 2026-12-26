import hashlib, json, os, pathlib, posixpath, shutil, stat, tarfile, time, zipfile
base = pathlib.Path('/workspace/scratch/ab208c869d0b/runtime_recovery')
archive = base / 'P196_Completion36_Optional_Runtime_51818078399.zip'
dest = base / 'runtime36'
manifest_bytes = (base / 'files_manifest.json').read_bytes()
receipt = json.loads((base / 'export_receipt.json').read_text())
assert hashlib.sha256(manifest_bytes).hexdigest() == receipt['files_manifest_sha256']
manifest = json.loads(manifest_bytes)
rows = manifest['files']
assert len(rows) == receipt['file_count']
def safe_path(name):
    q = pathlib.PurePosixPath(name.rstrip('/'))
    assert not q.is_absolute() and '..' not in q.parts and '.' not in q.parts and q.parts, ('unsafe path', name)
    assert str(q) == name.rstrip('/'), ('noncanonical path', name)
    return q
by_path = {}
for row in rows:
    key = str(safe_path(row['path']))
    assert key not in by_path, ('duplicate manifest path', key)
    assert row['kind'] in ('file', 'directory', 'symlink')
    by_path[key] = row
tar_path = base / 'runtime.tar.gz'
start = time.monotonic()
with zipfile.ZipFile(archive) as outer:
    assert outer.getinfo('runtime.tar.gz').file_size == receipt['archive_bytes']
    dig = hashlib.sha256()
    count = 0
    with outer.open('runtime.tar.gz') as src, tar_path.open('wb') as out:
        while True:
            chunk = src.read(4 * 1024 * 1024)
            if not chunk: break
            out.write(chunk); dig.update(chunk); count += len(chunk)
    assert count == receipt['archive_bytes'] and dig.hexdigest() == receipt['archive_sha256']
dest.mkdir(parents=True, exist_ok=True)
root = dest.resolve()
seen = set()
kinds = {'file':0, 'directory':0, 'symlink':0}
with tarfile.open(tar_path, 'r:gz') as tf:
    for item in tf:
        key = str(safe_path(item.name))
        assert key in by_path and key not in seen, ('unexpected or duplicate tar member', key)
        seen.add(key)
        row = by_path[key]
        out = dest.joinpath(*safe_path(key).parts)
        out.parent.mkdir(parents=True, exist_ok=True)
        assert out.parent.resolve().is_relative_to(root), ('escaping parent', key)
        kind = row['kind']; kinds[kind] += 1
        assert item.mode & 0o7777 == row['mode'], ('tar mode', key, item.mode, row['mode'])
        if kind == 'directory':
            assert item.isdir(), ('kind', key)
            assert not out.is_symlink(), ('directory symlink', key)
            out.mkdir(exist_ok=True)
            os.chmod(out, row['mode'])
        elif kind == 'symlink':
            assert item.issym(), ('kind', key)
            target = row['archived_target']
            assert item.linkname == target, ('symlink target', key, item.linkname, target)
            assert not pathlib.PurePosixPath(target).is_absolute()
            assert (out.parent / target).resolve().is_relative_to(root), ('escaping link', key, target)
            if out.is_symlink():
                assert os.readlink(out) == target, ('existing different symlink', key)
            else:
                assert not out.exists(), ('existing link collision', key)
                os.symlink(target, out)
        else:
            assert item.isfile() and item.size == row['bytes'], ('kind or size', key)
            assert not out.is_symlink(), ('file symlink', key)
            inp = tf.extractfile(item); assert inp is not None
            h = hashlib.sha256(); n = 0
            with inp, out.open('wb') as f:
                while True:
                    chunk = inp.read(4 * 1024 * 1024)
                    if not chunk: break
                    f.write(chunk); h.update(chunk); n += len(chunk)
            assert n == row['bytes'] and h.hexdigest() == row['sha256'], ('file digest', key)
            os.chmod(out, row['mode'])
assert seen == set(by_path), ('missing members', sorted(set(by_path) - seen))
checked = 0
for key, row in by_path.items():
    p = dest / key
    s = p.lstat()
    assert stat.S_IMODE(s.st_mode) == row['mode'], ('disk mode', key)
    if row['kind'] == 'directory':
        assert stat.S_ISDIR(s.st_mode)
    elif row['kind'] == 'symlink':
        assert stat.S_ISLNK(s.st_mode) and os.readlink(p) == row['archived_target']
        assert p.resolve().is_relative_to(root)
    else:
        assert stat.S_ISREG(s.st_mode) and s.st_size == row['bytes']
        h = hashlib.sha256()
        with p.open('rb') as f:
            for chunk in iter(lambda:f.read(4 * 1024 * 1024), b''): h.update(chunk)
        assert h.hexdigest() == row['sha256'], ('disk hash', key)
    checked += 1
report = {
    'schema':'p196-root129-runtime36-restoration-v1',
    'status':'ALL_PACKAGED_RUNTIME_FILES_VALIDATED_NO_BINARY_EXECUTION',
    'runtime_root':str(dest), 'entry_count':len(rows), 'validated_entries':checked,
    'kind_counts':kinds, 'manifest_sha256':receipt['files_manifest_sha256'],
    'tar_bytes':receipt['archive_bytes'],'tar_sha256':receipt['archive_sha256'],
    'toolchain':manifest['toolchain'],'checker_commit':manifest['checker_commit'],
    'lean_sha256':manifest['lean_sha256'],'checker_sha256':manifest['checker_sha256'],
    'elapsed_seconds':time.monotonic()-start,
    'proof_calls':0,'runtime_binary_executions':0,'p196_object_reads':0,
    'historical_source_gate_status':manifest['source_gate_status'],
    'portability':'NOT_YET_EXECUTED_ON_THIS_HOST'
}
(base / 'RUNTIME36_RESTORATION.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))

