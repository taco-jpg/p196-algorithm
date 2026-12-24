"""Inactive hosted preparation helpers. Importing this module starts no native work."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import tempfile

CONTROL = Path(__file__).resolve().parent
BASE = Path('/workspace/scratch/2cf5071bbd4d/rup19720_19847')
COMPLETE = BASE / 'complete_interface'
SPLIT = BASE / 'split_continuation'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
LOCAL = PREFIX + 'SavedRupGroup19735_19847'
LOCAL_SHA = '3e3bfce6faf2fc9c39a1545c698a00c5a3d32844e8a9e4c6b19f46c325619346'
REPOSITORY = 'taco-jpg/p196-algorithm'
if not __debug__:
    raise RuntimeError('Optimized Python is forbidden for these identity checks')


def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for b in iter(lambda: f.read(1024 * 1024), b''):
            h.update(b)
    return h.hexdigest()


def info(path):
    p = Path(path)
    return {'path': str(p), 'sha256': sha(p), 'bytes': p.stat().st_size}


def checked(pin):
    p = Path(pin['path'])
    assert p.is_file() and not p.is_symlink(), 'Missing regular pinned file: ' + str(p)
    assert p.stat().st_size == pin['bytes'] and sha(p) == pin['sha256'], 'Changed input: ' + str(p)
    return p


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()


def read_json(path):
    return json.loads(Path(path).read_bytes())


def save(path, value):
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    raw = json_bytes(value)
    fd, name = tempfile.mkstemp(dir=p.parent, prefix=p.name + '.')
    try:
        with os.fdopen(fd, 'wb') as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        os.replace(name, p)
    finally:
        if os.path.exists(name):
            os.unlink(name)


def safe_rel(name):
    p = PurePosixPath(name)
    assert p.parts and not p.is_absolute() and '..' not in p.parts and '\\' not in name
    assert p.as_posix() == name
    return Path(*p.parts)


def exact_install(raw, pin):
    p = Path(pin['path'])
    assert str(p).startswith('/workspace/scratch/'), 'Restore is limited to this isolated research tree'
    assert len(raw) == pin['bytes'] and hashlib.sha256(raw).hexdigest() == pin['sha256']
    p.parent.mkdir(parents=True, exist_ok=True)
    assert not any(x.is_symlink() for x in (p, *p.parents)), 'Restore symlink forbidden'
    if p.exists():
        checked(pin)
    else:
        with p.open('xb') as f:
            f.write(raw)
        checked(pin)


def verify_controls():
    manifest=read_json(CONTROL/'controls_manifest.json')
    for name,pin in manifest['files'].items():checked({'path':str(CONTROL/safe_rel(name)),**pin})
    plan=read_json(CONTROL/'plan.json')
    assert plan['schema']=='p196-root23-five-component-hosted-continuation-v1'
    assert plan['repository']==REPOSITORY
    assert plan['native_targets']==[r['module'] for r in plan['modules']]
    assert len(plan['modules'])==5 and LOCAL not in plan['native_targets']
    assert [r['endpoint_count'] for r in plan['modules']]==[1086,258,896,876,6]
    assert sum(r['endpoint_count'] for r in plan['modules'])==3122
    assert len({e for r in plan['modules'] for e in r['endpoints']})==3122
    assert plan['prior_group']['source_sha256']==LOCAL_SHA
    assert plan['prior_group']['object_sha256']=='ec7bbece892b21b358d4749ecb4fa2e500d5f77dc6ef86be3349a2de75c9e151'
    assert plan['limits']['address_space_bytes']==3*1024**3
    assert plan['limits']['stage_seconds']==1200 and plan['limits']['overall_controller_wall_seconds']==7350
    return plan
