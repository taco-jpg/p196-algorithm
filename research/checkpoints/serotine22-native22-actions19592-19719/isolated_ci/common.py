"""Pinned-file helpers for the isolated single-transport gate; no native calls."""
import hashlib
import json
import os
import re
import shutil
import tarfile
import tempfile
from pathlib import Path, PurePosixPath

CONTROL = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Verification requires Python assertions; optimized Python is forbidden')


def sha(path):
    value = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            value.update(chunk)
    return value.hexdigest()


def checked(path, expected, size=None):
    path = Path(path)
    assert path.is_file(), 'Missing pinned file: ' + str(path)
    if size is not None:
        assert path.stat().st_size == size, 'Size mismatch: ' + str(path)
    assert sha(path) == expected, 'SHA-256 mismatch: ' + str(path)
    return path


def read_json(path):
    return json.loads(Path(path).read_text())


def atomic_json(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = (json.dumps(data, sort_keys=True, indent=2) + '\n').encode()
    fd, name = tempfile.mkstemp(dir=path.parent, prefix=path.name + '.')
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(name, path)
    finally:
        if os.path.exists(name):
            os.unlink(name)


def safe_rel(value):
    path = PurePosixPath(value)
    assert value and not path.is_absolute() and '..' not in path.parts
    assert '\\' not in value and path.as_posix() == value.rstrip('/')
    return Path(*path.parts)


def module_path(module, suffix):
    assert re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)+', module)
    return Path(module.replace('.', '/')).with_suffix(suffix)


def copy_exact(source, target, expected=None):
    source, target = Path(source), Path(target)
    expected = expected or sha(source)
    checked(source, expected)
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        checked(target, expected)
    else:
        shutil.copyfile(source, target)
        checked(target, expected)
    return target


def extract_tar(archive, dest, manifest_name, manifest_sha=None, archive_prefix=None):
    dest = Path(dest)
    assert not dest.exists(), 'Fresh extraction directory required'
    dest.mkdir(parents=True)
    names = set()
    with tarfile.open(archive, 'r:gz') as bundle:
        for member in bundle:
            safe_rel(member.name)
            name = member.name
            if archive_prefix is not None:
                assert name.startswith(archive_prefix + '/'), 'Incorrect immutable archive prefix'
                name = name[len(archive_prefix) + 1:]
            relative = safe_rel(name)
            assert name not in names, 'Duplicate archive member'
            names.add(name)
            assert member.isfile(), 'Only regular checkpoint files are permitted'
            target = dest / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            with bundle.extractfile(member) as src, target.open('xb') as out:
                shutil.copyfileobj(src, out, 1024 * 1024)
    if manifest_sha:
        checked(dest / manifest_name, manifest_sha)
    manifest = read_json(dest / manifest_name)
    assert names == set(manifest) | {manifest_name}, 'Incomplete or unexpected checkpoint manifest'
    for name, digest in manifest.items():
        checked(dest / safe_rel(name), digest)
    return manifest


def verify_controls():
    manifest = read_json(CONTROL / 'controls_manifest.json')
    for name, digest in manifest.items():
        checked(CONTROL / safe_rel(name), digest)
    plan = read_json(CONTROL / 'plan.json')
    assert plan['schema'] == 'p196-r22-isolated-single-transport-ci-v1'
    assert [m['module'] for m in plan['modules']] == ['P196.FoldedDFAMonitor.Native22Refutation.SavedRupTransport19624_19719']
    assert sum(len(m['endpoints']) for m in plan['modules']) == plan['declared_endpoint_count'] == 276
    assert len(plan['frozen_imports']) == 5
    assert len({e for m in plan['modules'] for e in m['endpoints']}) == 276
    assert not plan.get('source_overrides'), 'Active single transport source is unchanged'
    return plan


def direct_imports(source):
    return [name for line in re.findall(r'^import\s+([^\n]+)', Path(source).read_text(), re.M)
            for name in line.split()]


def identity_projection(context):
    return {module: {key: record[key] for key in ('source_sha256', 'object_sha256') if key in record}
            for module, record in context.items()}


def source_guard(source):
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|run_cmd|run_elab|run_meta|addDecl|implemented_by|unsafe|elab)\b|#eval|set_option debug\.',
                         Path(source).read_text()), 'Unpermitted source construct'


def validate_original_stage_command(record, item, stage, contract):
    """Check historical argument/path roles without rewriting them to CI paths."""
    source = str(Path(contract['cwd']) / module_path(item['module'], '.lean'))
    obj = str(Path(contract['object_root']) / module_path(item['module'], '.olean'))
    audit = str(Path(contract['cwd']) / ('Audit' + item['module'].rsplit('.', 1)[-1] + '.lean'))
    assert record['context_version'] == 2
    assert record['source_path'] == source and record['object_path'] == obj
    assert record['cwd'] == contract['cwd'] and record['environment'] == contract['environment']
    assert record.get('thread_limit', 1) == 1
    assert record['stage'] == stage
    prefix = contract['lean_command_prefix']
    expected = (prefix + ['-o', obj, source] if stage == 'compile' else
                [contract['checker_path'], '--verbose', item['module']] if stage == 'replay' else
                prefix + [audit])
    assert record['command'] == expected, 'Original native command does not bind exact recorded source/object roles'
