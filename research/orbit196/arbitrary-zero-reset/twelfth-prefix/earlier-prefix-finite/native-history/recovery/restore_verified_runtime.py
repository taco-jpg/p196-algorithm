from pathlib import Path, PurePosixPath
import collections, hashlib, json, os, subprocess, tarfile, time, zipfile

BASE = Path(__file__).resolve().parent
ARCHIVE = BASE / 'P196_Completion36_Optional_Runtime_51818078399.zip'
RUNTIME = BASE / 'runtime36'
EXACT = BASE / 'exact38'

def digest_file(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda: f.read(1024 * 1024), b''):
            h.update(b)
    return h.hexdigest()

def safe_path(root, name):
    p = PurePosixPath(name)
    assert not p.is_absolute() and '..' not in p.parts and p.parts, name
    out = root.joinpath(*p.parts)
    assert out.resolve().is_relative_to(root.resolve()), name
    return out

def git_blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

started = time.monotonic()
assert not RUNTIME.exists(), 'Runtime destination already exists; refuse overwrite.'
assert not EXACT.exists(), 'Exact38 destination already exists; refuse overwrite.'
with zipfile.ZipFile(ARCHIVE) as z:
    mb = z.read('files_manifest.json')
    assert hashlib.sha256(mb).hexdigest() == '5e815ff6e9cc0103b0e54cd251810aadae9780b7f70d43b2b2f9b0bbe40c96b0'
    manifest = json.loads(mb)
    files = {x['path']: x for x in manifest['files']}
    assert len(files) == len(manifest['files']) == 5116
    tarpath = BASE / 'runtime.tar.gz'
    with z.open('runtime.tar.gz') as src, tarpath.open('xb') as dst:
        h = hashlib.sha256()
        for b in iter(lambda: src.read(1024 * 1024), b''):
            h.update(b); dst.write(b)
    assert h.hexdigest() == '0abff6b8f27b89fd44f5274dadc1f7fb4ac37cad1da065569d1ed94a5a1090a7'
    (BASE / 'runtime_manifest.json').write_bytes(mb)
    (BASE / 'runtime_export_receipt.json').write_bytes(z.read('export_receipt.json'))
RUNTIME.mkdir()
seen = set()
kinds = collections.Counter()
with tarfile.open(tarpath, 'r|gz') as tar:
    for member in tar:
        name = member.name.rstrip('/')
        assert name in files and name not in seen, name
        rec = files[name]; out = safe_path(RUNTIME, name)
        assert member.mode == rec['mode'], name
        out.parent.mkdir(parents=True, exist_ok=True)
        if rec['kind'] == 'directory':
            assert member.isdir(), name
            out.mkdir(exist_ok=True); os.chmod(out, rec['mode'])
        elif rec['kind'] == 'file':
            assert member.isfile() and member.size == rec['bytes'], name
            h = hashlib.sha256(); count = 0
            with tar.extractfile(member) as src, out.open('xb') as dst:
                for b in iter(lambda: src.read(1024 * 1024), b''):
                    h.update(b); dst.write(b); count += len(b)
            assert count == rec['bytes'] and h.hexdigest() == rec['sha256'], name
            os.chmod(out, rec['mode'])
        elif rec['kind'] == 'symlink':
            assert member.issym() and member.linkname == rec['archived_target'], name
            assert not PurePosixPath(member.linkname).is_absolute(), name
            assert (out.parent / member.linkname).resolve().is_relative_to(RUNTIME.resolve()), name
            out.symlink_to(member.linkname)
        else:
            raise AssertionError(rec)
        kinds[rec['kind']] += 1; seen.add(name)
assert seen == set(files)

carrier = BASE / 'inputs' / 'P196_Exact38_A0_Transfer_2026-12-27.zip'
assert carrier.stat().st_size == 11815226
assert digest_file(carrier) == '5e7ed15394efb500783ee3f1419668308ec6c0569a7d4e777ff2a9914ccc14a6'
EXACT.mkdir()
with zipfile.ZipFile(carrier) as z:
    inventory = json.loads(z.read('EXACT38_INVENTORY.json'))
    expected = {r['destination']: r for r in inventory['files']}
    expected.update({r['path']: r for r in inventory['metadata']})
    assert len(inventory['files']) == 114 and len(expected) == 120
    assert set(z.namelist()) == set(expected) | {'EXACT38_INVENTORY.json'}
    assert len(z.namelist()) == 121
    for name in z.namelist():
        b = z.read(name)
        if name in expected:
            rec = expected[name]
            assert len(b) == rec['bytes'], name
            assert hashlib.sha256(b).hexdigest() == rec['sha256'], name
            assert git_blob(b) == rec['git_blob'], name
        out = safe_path(EXACT, name); out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(b)
lean = RUNTIME / 'lean4/bin/lean'
assert digest_file(lean) == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
shared = RUNTIME / 'lean4/lib/lean/libleanshared.so'
assert digest_file(shared) == '2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d'
checker_records = [r for r in files.values() if r.get('sha256') == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9']
assert len(checker_records) == 1
checker = RUNTIME / checker_records[0]['path']
assert digest_file(checker) == checker_records[0]['sha256']
p = subprocess.run([str(lean), '--version'], capture_output=True, text=True, timeout=20)
assert p.returncode == 0, p.stderr
receipt = {'schema': 'p196-manager365-runtime36-exact38-restoration-v1', 'runtime_entries': len(seen), 'kinds': dict(kinds), 'runtime': str(RUNTIME), 'lean': str(lean), 'checker': str(checker), 'lean_version_stdout': p.stdout, 'lean_version_stderr': p.stderr, 'lean_version_exit': p.returncode, 'exact38': str(EXACT), 'exact38_records': len(inventory['files']), 'exact38_payload_bytes': sum(r['bytes'] for r in inventory['files']), 'exact38_modules': inventory['modules'], 'elapsed_seconds': time.monotonic() - started, 'native_proof_calls': 0, 'runtime_scope': 'Exact Runtime36 restored locally; no R95 equivalence inferred', 'prior_restore_locator': {'git_blob': '683edee711bf469e1ade56b3903d97813505a85c', 'fetch': '404; not executed'}, 'implementation': 'New explicit manifest-validated restoration; no producer build or original reacquisition'}
(BASE / 'RESTORATION_RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
