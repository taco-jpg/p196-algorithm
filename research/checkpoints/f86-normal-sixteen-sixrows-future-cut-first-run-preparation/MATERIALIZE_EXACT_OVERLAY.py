from pathlib import Path
import ast, errno, hashlib, json, os, shutil

root = Path(__file__).resolve().parent
assert str(root) == "/workspace/scratch/cap-normal-sixteen-sixrows-future-cut-first-native-0001"
plan_path = root / 'PLANNED_OBJECT_OVERLAY.json'
plan = json.loads(plan_path.read_text())
runtime = json.loads((root / 'RUNTIME_BINDINGS.json').read_text())

def pin(path):
    path = Path(path)
    assert path.is_file() and not path.is_symlink()
    size = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    seen = 0
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1048576), b''):
            seen += len(chunk)
            sha.update(chunk)
            git.update(chunk)
    assert seen == size
    return {'bytes': size, 'sha256': sha.hexdigest(), 'git_blob_sha1': git.hexdigest(), 'mode': '100644'}

assert pin(plan_path)['sha256'] == 'adab538efc276a8129fcfde70a019200345c0af564bceb0639de6cb7b9fd1949'
rows = plan['module_path_and_whole_byte_bindings']
assert len(rows) == 55 and len({r['relative_path'] for r in rows}) == 55
assert sum(r['role'] == 'pinned_input' for r in rows) == 54
assert sum(r['role'] == 'pinned_foundation' for r in rows) == 1
assert all(Path(r['overlay_path']) == root / 'objects' / r['relative_path'] for r in rows)
assert all('..' not in Path(r['relative_path']).parts and not Path(r['relative_path']).is_absolute() for r in rows)
assert not (root / 'objects').exists() and not (root / 'source').exists()
assert not (root / 'PHYSICAL_OVERLAY_READBACK.json').exists()
assert not (root / 'PHYSICAL_OVERLAY_PREPARATION.json').exists()
assert not (root / 'attempt_01/LEAN_VERIFICATION.json').exists()
assert not any((root / 'attempt_01').glob('*.log'))
assert not any((root / 'attempt_01').glob('*.resource.json'))
authority = json.loads((root / 'attempt_01/NATIVE_SLOT_AUTHORITY.json').read_text())
assert authority['authorized'] is False
ast.parse((root / 'attempt_01/verify_three_stages.py').read_text())
allowed = sorted(os.sched_getaffinity(0))
assert 2 in allowed
runtime_checks = {}
for key in ['compiler', 'checker']:
    row = runtime[key]
    expected = {k: row[k] for k in ['bytes', 'sha256', 'git_blob_sha1', 'mode']}
    assert pin(row['path']) == expected
    runtime_checks[key] = expected
for row in rows:
    assert pin(row['original_path']) == row['expected_binding']
for row in plan['source_and_audit_copies']:
    assert pin(row['original_path']) == row['binding']
free = shutil.disk_usage(root).free
required = plan['input_bytes'] + sum(r['binding']['bytes'] for r in plan['source_and_audit_copies']) + 33554432
assert free >= required
with (root / 'PHYSICAL_OVERLAY_PREPARATION.json').open('x') as f:
    f.write(json.dumps({'schema': 1, 'status': 'MATERIALIZATION_STARTED_NO_NATIVE',
        'plan': pin(plan_path), 'all_original_inputs_verified': True,
        'allowed_affinity': allowed, 'selected_cpu': 2,
        'free_bytes_before': free, 'conservative_required_bytes': required,
        'native_processes': 0}, indent=2) + '\n')
(root / 'objects').mkdir()
(root / 'source').mkdir()
installed = []
for row in rows:
    src, dst = Path(row['original_path']), Path(row['overlay_path'])
    dst.parent.mkdir(parents=True, exist_ok=True)
    assert not dst.exists()
    try:
        os.link(src, dst)
        method = 'same_filesystem_hardlink'
    except OSError as error:
        if error.errno != errno.EXDEV:
            raise
        with src.open('rb') as inp, dst.open('xb') as out:
            shutil.copyfileobj(inp, out, 1048576)
            out.flush()
            os.fsync(out.fileno())
        method = 'exact_cross_filesystem_stream_copy'
    assert pin(src) == row['expected_binding'] == pin(dst)
    installed.append({'module': row['module'], 'relative_path': row['relative_path'],
        'original_path': str(src), 'overlay_path': str(dst), 'binding': pin(dst),
        'transfer': method, 'original_device': src.stat().st_dev,
        'overlay_device': dst.stat().st_dev, 'original_inode': src.stat().st_ino,
        'overlay_inode': dst.stat().st_ino})
for row in plan['source_and_audit_copies']:
    src, dst = Path(row['original_path']), Path(row['overlay_path'])
    with src.open('rb') as inp, dst.open('xb') as out:
        shutil.copyfileobj(inp, out, 1048576)
    assert pin(src) == row['binding'] == pin(dst)
for row in rows:
    assert pin(row['original_path']) == row['expected_binding'] == pin(row['overlay_path'])
for key in ['compiler', 'checker']:
    assert pin(runtime[key]['path']) == runtime_checks[key]
receipt = {'schema': 1, 'status': 'PASS_STREAMED_EXACT55_OVERLAY_NO_NATIVE',
    'plan': pin(plan_path), 'rows': installed,
    'project_inputs': 54, 'separate_foundation': 1, 'total_inputs': 55,
    'source_and_audit_copies': plan['source_and_audit_copies'],
    'runtime': runtime_checks, 'whole5145_runtime_equivalence': False,
    'allowed_affinity': allowed, 'selected_cpu': 2, 'cpus': 1,
    'wrapper_python_ast': 'PASS', 'native_processes': 0,
    'source_and_audit_execution': 0, 'parent_stages_rerun': 0,
    'authority_still_disabled': True, 'root_review_and_fresh_native_claim_pending': True}
with (root / 'PHYSICAL_OVERLAY_READBACK.json').open('x') as f:
    f.write(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'status': receipt['status'], 'inputs': len(installed),
    'native_processes': 0, 'authority': False, 'readback': pin(root / 'PHYSICAL_OVERLAY_READBACK.json')}))
