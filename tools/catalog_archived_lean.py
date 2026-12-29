"""Classify exact loose historical Lean files without admitting them to the active build."""
import hashlib
import json
from pathlib import PurePosixPath
import re
import stat

MANIFEST = 'docs/audit/archived_lean_paths.json'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError('Archived Lean classification: ' + message)


def regular(root, paths, name):
    path = PurePosixPath(name)
    require(path.as_posix() == name and not path.is_absolute() and '..' not in path.parts,
            'unsafe path ' + name)
    require(name in paths, 'missing pinned file ' + name)
    file = root / name
    mode = file.lstat().st_mode
    require(stat.S_ISREG(mode) and not mode & stat.S_IXUSR, 'unexpected file mode ' + name)
    return file.read_bytes()


def load(root, paths):
    """Return path -> (evidence role, original checkpoint import universe)."""
    paths = set(paths)
    if MANIFEST not in paths:
        return {}
    manifest = json.loads(regular(root, paths, MANIFEST))
    require(manifest.get('schema') == 1 and isinstance(manifest.get('checkpoints'), list), 'invalid manifest')
    archived = {}
    for entry in manifest['checkpoints']:
        prefix = entry['root']
        require(re.fullmatch(r'research/checkpoints/[A-Za-z0-9_-]+', prefix), 'invalid checkpoint root')
        receipt_raw = regular(root, paths, entry['receipt'])
        require(digest(receipt_raw) == entry['receipt_sha256'], 'independent receipt digest differs')
        receipt = json.loads(receipt_raw)
        require(receipt['exact_head'] == entry['original_head'] and receipt['native_verification'] == 'PASS'
                and receipt['integration_readiness'] == 'BLOCKED', 'receipt scope differs')
        providers_path = prefix + '/evidence/providers.json'
        provider_raw = regular(root, paths, providers_path)
        require(git_blob(provider_raw) == entry['providers_git_blob'], 'provider manifest differs')
        providers = json.loads(provider_raw)
        require(len(providers) == entry['provider_count'], 'provider count differs')
        require(all(re.fullmatch(r'[0-9a-f]{64}', p.get('source', '')) and
                    re.fullmatch(r'[0-9a-f]{64}', p.get('olean', '')) for p in providers.values()),
                'provider identities missing')
        modules = receipt['modules']
        names = {m['module'] for m in modules}
        require(len(names) == len(modules) == receipt['accepted_modules'] == receipt['selected_modules'],
                'receipt module counts differ')
        closure = frozenset(providers) | names
        seen = set()
        for m in modules:
            module = m['module']
            require(re.fullmatch(r'P196(?:\.[A-Za-z0-9_]+)+', module), 'invalid module name')
            require(m['status'] == 'PASS' and m['retained_inputs_revalidated'] is True and
                    {s['stage'] for s in m['stages']} == {'compile', 'replay', 'audit'},
                    'module lacks independent scoped checks: ' + module)
            src = prefix + '/src/' + module.replace('.', '/') + '.lean'
            audit = prefix + '/audit/' + module.rsplit('.', 1)[-1] + '.lean'
            snapshot = 'snapshots/' + str(receipt['pr']) + '/'
            for name, receipt_path, sha, role in (
                (src, m['source'], m['source_sha256'], 'archived-independently-checked-source'),
                (audit, m['original_audit'], m['original_audit_sha256'], 'archived-original-audit-input'),
            ):
                require(receipt_path == snapshot + name, 'receipt path differs: ' + name)
                require(name not in archived and name in entry['git_blobs'], 'duplicate or unpinned path: ' + name)
                raw = regular(root, paths, name)
                require(digest(raw) == sha and git_blob(raw) == entry['git_blobs'][name],
                        'historical source bytes differ: ' + name)
                archived[name] = (role, closure)
                seen.add(name)
        require(seen == set(entry['git_blobs']), 'manifest contains unclassified paths')
    return archived


def partition(paths, registered, archived):
    """Every raw Lean path must be registered or explicitly content-bound historical evidence."""
    raw = {p for p in paths if p.endswith('.lean')}
    require(not (set(archived) & registered), 'archive overlaps active registry')
    require(set(archived) <= raw, 'archived path missing from inventory')
    active = raw - set(archived)
    if active != registered:
        raise ValueError(f'Lean registry mismatch: unregistered={sorted(active-registered)}, missing={sorted(registered-active)}')
    return active


def check_imports(imports, active, archived, module_path):
    """Do not allow an archival input to satisfy a current active dependency."""
    missing = []
    historical_missing = []
    for path, module in imports:
        if module != 'P196' and not module.startswith('P196.'):
            continue
        if path in archived:
            if module not in archived[path][1]:
                historical_missing.append((path, module))
        elif module_path(module) not in active:
            missing.append((path, module))
    if missing:
        raise ValueError(f'Missing repository Lean imports: {missing}')
    require(not historical_missing, f'imports outside pinned checkpoint closure: {historical_missing}')
