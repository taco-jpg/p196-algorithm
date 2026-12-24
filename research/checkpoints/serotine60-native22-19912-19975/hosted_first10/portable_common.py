"""Portable byte-identity and audit helpers; no native proof execution."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import tarfile

PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
PRIOR_MODULE = PREFIX + 'SavedRupDirect19963'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
STRICT_FLAGS = ['-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false']
LIMITS = {'address_space_bytes': 3 * 1024**3, 'cpu_seconds': 1200,
          'wall_seconds': 1200, 'native_processes': 1, 'cpu_affinity_count': 1,
          'total_run_seconds': 4500}

def require(test, message):
    if not test:
        raise ValueError(message)

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def file_sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def pin(path):
    path = Path(path)
    return {'bytes': path.stat().st_size, 'sha256': file_sha(path)}

def verify(path, expected):
    require(Path(path).is_file() and not Path(path).is_symlink(), 'regular file required: ' + str(path))
    actual = pin(path)
    require(actual['sha256'] == expected['sha256'] and
            ('bytes' not in expected or actual['bytes'] == expected['bytes']),
            'frozen file mismatch: ' + str(path))
    return actual

def save_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.tmp.' + str(os.getpid()))
    with temporary.open('w') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n'); stream.flush(); os.fsync(stream.fileno())
    os.replace(temporary, path)

def uncomment(text):
    result, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        if depth:
            if text[i:i + 2] == '/-': depth, i = depth + 1, i + 2
            elif text[i:i + 2] == '-/': depth, i = depth - 1, i + 2
            else: result.append('\n' if text[i] == '\n' else ' '); i += 1
        elif quoted:
            result.append(text[i])
            if text[i] == '\\' and i + 1 < len(text):
                result.append(text[i + 1]); i += 2; continue
            if text[i] == '"': quoted = False
            i += 1
        elif text[i:i + 2] == '/-': depth, i = 1, i + 2; result.append(' ')
        elif text[i:i + 2] == '--':
            end = text.find('\n', i); i = len(text) if end < 0 else end
        else: quoted = text[i] == '"'; result.append(text[i]); i += 1
    require(depth == 0, 'unterminated Lean comment')
    return ''.join(result)

def imports(text):
    text = uncomment(text)
    names = [] if re.search(r'^\s*prelude\s*$', text, re.M) else ['Init']
    for row in re.findall(r'^\s*import\s+([^\n]+)', text, re.M): names.extend(row.split())
    require(all(re.fullmatch(r'[A-Za-z0-9_.]+', n) for n in names), 'unsupported import syntax')
    return list(dict.fromkeys(names))

def source_endpoints(text):
    namespace, endpoints = '', []
    for line in uncomment(text).splitlines():
        m = re.fullmatch(r'namespace\s+(\S+)', line.strip())
        if m: namespace = m[1]
        m = re.fullmatch(r'#print\s+axioms\s+(\S+)', line.strip())
        if m: endpoints.append(m[1] if m[1].startswith('Agent104.') else namespace + '.' + m[1])
    require(endpoints and len(endpoints) == len(set(endpoints)), 'unique nonempty endpoints')
    return endpoints

def audit_text(module, endpoints):
    lines = ['import ' + module, 'set_option autoImplicit false',
             'set_option Elab.async false', 'set_option pp.fullNames true']
    for name in endpoints:
        ns = name.rsplit('.', 1)[0]
        if name.endswith('.saved_local_unsat'):
            lines.append('#check (' + name + ' : Std.Sat.CNF.Unsat ' + ns + '.localFormula)')
        elif name.endswith('.saved_clause_entailment'):
            lines.append('#check (' + name + ' : Agent104.DFASafety.Native22Refutation.RupComposition.EntailsClause '
                         + ns + '.savedHints ' + ns + '.savedLearned)')
        else: lines.append('#check ' + name)
        lines.append('#print axioms ' + name)
    return '\n'.join(lines) + '\n'

def parse_axioms(text, endpoints):
    rows = [(n, [x.strip() for x in v.split(',') if x.strip()]) for n, v in
            re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text, re.S)]
    rows.extend((n, []) for n in re.findall(r"'([^']+)' does not depend on any axioms", text))
    result = dict(rows)
    require(len(rows) == len(endpoints) and set(result) == set(endpoints), 'exact axiom endpoint set')
    require(all(set(v) <= ALLOWED_AXIOMS for v in result.values()), 'unapproved axiom')
    return result

def stage_evidence(stage, text, module, endpoints):
    require(not re.search(r'(?im)\b(?:warning|error):', text), 'warning/error diagnostic')
    if stage == 'replay':
        require(text.strip() == 'replaying ' + module, 'exact single-module replay')
        return {'replayed_modules': [module]}
    result = {'axioms': parse_axioms(text, endpoints)}
    if stage == 'audit':
        require(all(re.search(re.escape(n) + r'\s*:', text) for n in endpoints), 'typed endpoint missing')
        result['checked_endpoints'] = endpoints
    return result

def safe_member(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and '..' not in p.parts and '\\' not in name, 'unsafe archive member')
    return p

def restore_tar(path, destination, archive_pin, manifest_sha):
    verify(path, archive_pin)
    destination = Path(destination); destination.mkdir(parents=True, exist_ok=True)
    with tarfile.open(path, 'r|gz') as archive:
        members = iter(archive)
        first = next(members)
        require(first.name == 'MANIFEST.json' and first.isfile(), 'manifest must be first')
        data = archive.extractfile(first).read()
        require(digest(data) == manifest_sha, 'manifest hash')
        manifest = json.loads(data); wanted = {x['member']: x for x in manifest['files']}
        require(len(wanted) == len(manifest['files']), 'duplicate manifest members')
        seen = set()
        for member in members:
            safe_member(member.name)
            require(member.isfile() and member.name in wanted and member.name not in seen, 'unexpected archive member')
            seen.add(member.name); row = wanted[member.name]
            require(member.size == row['bytes'], 'archive member size')
            target = destination / member.name; target.parent.mkdir(parents=True, exist_ok=True)
            require(not any(p.is_symlink() for p in [target, *target.parents]), 'real archive directories')
            incoming = archive.extractfile(member); h, count = hashlib.sha256(), 0
            if target.exists(): verify(target, row); sink = None
            else: sink = target.open('xb')
            try:
                for block in iter(lambda: incoming.read(1024 * 1024), b''):
                    h.update(block); count += len(block)
                    if sink: sink.write(block)
            finally:
                if sink: sink.close()
            require(count == row['bytes'] and h.hexdigest() == row['sha256'], 'archive member hash')
        require(seen == set(wanted), 'incomplete archive')
    (destination / 'MANIFEST.json').write_bytes(data)
    return manifest
