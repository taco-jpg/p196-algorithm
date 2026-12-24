"""Exact packet bindings shared by the isolated incoming-profile proof stages."""
import hashlib, importlib.util, json, os
from pathlib import Path, PurePosixPath

ROOT = Path('/workspace/scratch/41adaf5a294f')
OWN = ROOT / 'root_incoming_profile_quotient'
BASE = OWN / 'native/lean'
PACKAGE = Path(__file__).resolve().parent
REPOSITORY = 'taco-jpg/p196-algorithm'
MODULE_PREFIX = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.'
def need(ok, message):
    if not ok: raise RuntimeError(message)
def sha(path):
    with Path(path).open('rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()
def raw_sha(raw): return hashlib.sha256(raw).hexdigest()
def safe(value):
    p = PurePosixPath(value)
    need(not p.is_absolute() and p.parts and '..' not in p.parts and
         chr(92) not in value and p.as_posix() == value, 'Unsafe relative path')
    return p
def write_new(path, raw):
    path = Path(path); path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as f: f.write(raw); f.flush(); os.fsync(f.fileno())
def record(path, data):
    path = Path(path); path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name+'.next')
    with temporary.open('x') as f:
        json.dump(data, f, indent=2, sort_keys=True); f.write('\n'); f.flush(); os.fsync(f.fileno())
    os.replace(temporary, path)
def load_module(name, path, expected):
    need(sha(path) == expected, 'Pinned helper differs: '+str(path))
    spec=importlib.util.spec_from_file_location(name, path)
    module=importlib.util.module_from_spec(spec); spec.loader.exec_module(module); return module
def plan():
    need(__debug__, 'Python optimization forbidden')
    dispatch=json.loads((PACKAGE/'dispatch.json').read_text())
    need(sha(PACKAGE/'plan.json') == dispatch['plan_sha256'], 'Plan differs from reviewed dispatch')
    value=json.loads((PACKAGE/'plan.json').read_text())
    for name, row in value['files'].items():
        p=PACKAGE/safe(name)
        need(p.is_file() and p.stat().st_size == row['bytes'] and sha(p) == row['sha256'],
             'Frozen packet file differs: '+name)
    return value, dispatch
def protected_snapshot(value):
    result={}
    for row in value['imports']:
        stem=BASE/Path(*row['module'].split('.'))
        for suffix,key in [('.lean','source_sha256'),('.olean','object_sha256')]:
            path=stem.with_suffix(suffix)
            need(path.is_file() and sha(path) == row[key], 'Protected import differs: '+str(path))
            result[str(path)]=row[key]
    return result
def assert_snapshot(snapshot):
    for path,pin in snapshot.items(): need(sha(path)==pin, 'Protected input changed: '+path)
