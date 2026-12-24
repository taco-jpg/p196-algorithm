#!/usr/bin/env python3
"""One accepted Foundation intake; no compiler/checker execution. CLI is read-only."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, shutil, tarfile, tempfile, types

PACKET = Path(__file__).resolve().parent
REPO = PACKET.parents[3]
TARGET = 'P196.Prefix10176.SeventeenBranchControl'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
TARGETS = [TARGET]
TOOLCHAIN = 'leanprover/lean4:v4.19.0'
CACHE_KEY = 'lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-5b334ea028bc39250d906c2248188b7db70b8539-51659011572-1'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
OLD_PACKET = 'research/checkpoints/serotine69-twozero-20261224/'
IDENTITY_SHA256 = '64b07629bb5a3150bf68b168ed707e1e684df2fb6a8e7816ad9113422982dc39'
RULES_SHA256 = '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''): h.update(block)
    return h.hexdigest()

def read(path): return json.loads(Path(path).read_text())

def relative(root, name, existing=True):
    assert isinstance(name, str) and name
    rel = PurePosixPath(name)
    assert not rel.is_absolute() and '..' not in rel.parts
    p = root.joinpath(*rel.parts)
    assert p.resolve().is_relative_to(root.resolve()) and not p.is_symlink()
    if existing: assert p.is_file(), 'missing input: ' + str(p)
    return p

def bound(root, entry):
    p = relative(root, entry['path'])
    assert re.fullmatch(r'[0-9a-f]{64}', entry['sha256']) and sha(p) == entry['sha256']
    return p

PLAN_PATH = PACKET / 'plan.json'
INITIAL_PLAN = read(PLAN_PATH)
INITIAL_PLAN_SHA256 = sha(PLAN_PATH)
assert INITIAL_PLAN['target'] == TARGET
assert INITIAL_PLAN['expected_example_count'] == 2
if INITIAL_PLAN['status'] == 'PENDING_FINAL_SOURCE_FREEZE':
    assert INITIAL_PLAN['endpoints'] == []
    assert INITIAL_PLAN['source']['sha256'] is None and INITIAL_PLAN['audit']['sha256'] is None
else:
    assert INITIAL_PLAN['status'] == 'SOURCE_READY_UNCOMPILED'
    assert len(INITIAL_PLAN['endpoints']) == len(set(INITIAL_PLAN['endpoints'])) == 2
    assert all(re.fullmatch(re.escape(TARGET) + r'\.[A-Za-z_][A-Za-z_0-9]*', n) for n in INITIAL_PLAN['endpoints'])
ENDPOINTS = {TARGET: [n.removeprefix(TARGET + '.') for n in INITIAL_PLAN['endpoints']]}
SOURCE_HASHES = {TARGET: INITIAL_PLAN['source']['sha256']}

def validate_lean(rules, path, imports):
    text = path.read_text(); clean = rules.strip(text)
    assert rules.imports(text) == imports
    assert not list(rules.banned_matches(clean)) and not list(rules.meta_matches(clean))
    assert not re.search(r'^[ \t]*(?:macro|macro_rules|syntax|declare_syntax_cat)\b', clean, re.M)
    assert not re.search(r'set_option\s+(?:autoImplicit\s+true|warningAsError\s+false|Elab\.async\s+true)', clean)
    return clean

def load_selected(intake, archive_path):
    foundation, = intake['modules']
    entries = [foundation[kind] for kind in ('source', 'object', 'trace')]
    entries.append(foundation['acceptance']['receipt'])
    assert len({e['member'] for e in entries}) == 4
    assert all(e['archive_id'] == 'foundation_existing_tar' for e in entries)
    blobs = {}
    with tarfile.open(archive_path, 'r:gz') as archive:
        names = [m.name for m in archive.getmembers()]
        for entry in entries:
            name = entry['member']; assert names.count(name) == 1
            member = archive.getmember(name)
            assert member.isfile() and member.size == entry['bytes']
            stream = archive.extractfile(member); assert stream is not None
            raw = stream.read()
            assert len(raw) == entry['bytes'] and hashlib.sha256(raw).hexdigest() == entry['sha256']
            blobs[('foundation_existing_tar', name)] = raw
    assert len(blobs) == 4
    return blobs

def materialize_selected(blobs, enabled):
    paths = {k: relative(PACKET, 'accepted-inputs/' + k[0] + '/' + k[1], False) for k in blobs}
    for key, p in paths.items():
        if p.exists(): assert p.is_file() and sha(p) == hashlib.sha256(blobs[key]).hexdigest()
    if enabled:
        missing = sum(len(blobs[k]) for k, p in paths.items() if not p.exists())
        assert shutil.disk_usage(PACKET).free >= missing + 128 * 1024**2, 'insufficient intake disk space'
        for key, p in paths.items():
            if p.exists(): continue
            p.parent.mkdir(parents=True, exist_ok=True); temporary = None
            try:
                with tempfile.NamedTemporaryFile(dir=p.parent, prefix='.intake-', delete=False) as stream:
                    temporary = Path(stream.name); stream.write(blobs[key])
                temporary.chmod(0o444); assert not p.exists(); temporary.replace(p)
            finally:
                if temporary is not None and temporary.exists(): temporary.unlink()
    return paths

def preflight(materialize=True):
    assert sha(PLAN_PATH) == INITIAL_PLAN_SHA256
    plan = read(PLAN_PATH); assert plan == INITIAL_PLAN
    assert plan['status'] == 'SOURCE_READY_UNCOMPILED', 'final two-endpoint source/audit freeze pending'
    assert plan['direct_imports'] == [FOUNDATION] and plan['expected_example_count'] == 2
    assert len(plan['endpoints']) == 2
    intake_path = bound(PACKET, plan['dependency_intake']); intake = read(intake_path)
    assert intake['status'] == 'EXACT_ORIGINAL_ACCEPTED_FOUNDATION'
    assert intake['toolchain'] == TOOLCHAIN
    assert intake['new_target_module'] == TARGET and intake['new_target_endpoint_count'] == 2
    assert intake['accepted_project_module_count'] == intake['object_install_count'] == 1
    assert intake['accepted_project_import_closure'] == [FOUNDATION]
    assert intake['selected_member_count'] == 4
    assert list(intake['archives']) == ['foundation_existing_tar']
    assert [m['module'] for m in intake['modules']] == [FOUNDATION]
    spec = intake['archives']['foundation_existing_tar']
    archive_path = relative(REPO, spec['repository_path'])
    assert archive_path.stat().st_size == spec['bytes'] and sha(archive_path) == spec['sha256']
    identity_path = relative(REPO, OLD_PACKET + 'producing-checker-identity.json')
    rules_path = relative(REPO, OLD_PACKET + 'lean_source.py')
    assert sha(identity_path) == IDENTITY_SHA256 and sha(rules_path) == RULES_SHA256
    identity = read(identity_path)
    assert identity['cache_key'] == CACHE_KEY
    assert identity['source_commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
    assert identity['binary_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    assert identity['binary_bytes'] == 154840392 and identity['tracked_changes'] == []
    assert identity['local_runtime_identity_substituted'] is False
    # Load only the hash-pinned existing lexical helper, without pycache writes.
    rules = types.ModuleType('p196_original_lean_rules')
    exec(compile(rules_path.read_text(), str(rules_path), 'exec'), rules.__dict__)
    source = bound(REPO, plan['source']); audit = bound(REPO, plan['audit'])
    assert source.stat().st_size == plan['source']['bytes']
    assert audit.stat().st_size == plan['audit']['bytes']
    source_clean = validate_lean(rules, source, [FOUNDATION])
    audit_clean = validate_lean(rules, audit, [TARGET]); names = plan['endpoints']
    source_prints = re.findall(r'^[ \t]*#print axioms\s+(\S+)', source_clean, re.M)
    assert [n if n.startswith(TARGET + '.') else TARGET + '.' + n for n in source_prints] == names
    assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', audit_clean, re.M) == names
    checks = re.findall(r'^[ \t]*#check\s+@?(\S+)', audit_clean, re.M)
    assert checks == [] or checks == names
    assert len(re.findall(r'^[ \t]*example\b', audit_clean, re.M)) == 2
    application = r':=\s*(?:@\s*|by\s+exact\s+@?)(' + re.escape(TARGET) + r'\.[A-Za-z_][A-Za-z_0-9]*)\b'
    assert re.findall(application, audit_clean) == names
    blobs = load_selected(intake, archive_path)
    foundation, = intake['modules']
    def data(entry): return blobs[(entry['archive_id'], entry['member'])]
    assert rules.imports(data(foundation['source']).decode()) == ['Std']
    original_report = json.loads(data(foundation['acceptance']['receipt']))
    key = hashlib.sha256(TOOLCHAIN.encode() + data(foundation['object']) + data(foundation['trace'])).hexdigest()
    assert original_report['status'] == 'passed' and original_report['errors'] == []
    assert original_report['toolchain'] == TOOLCHAIN
    assert original_report['source_commit'] == foundation['acceptance']['source_commit'] == '92af573a93dc23479019fd189ca711318fb086a1'
    assert original_report['source_modules_sha256'][FOUNDATION] == foundation['source']['sha256']
    replay = original_report['phases']['kernel_replay']; assert replay['status'] == 'passed'
    assert replay['accepted_module_keys'][FOUNDATION] == key == foundation['acceptance']['accepted_key']
    destinations = materialize_selected(blobs, materialize)
    def path(entry): return str(destinations[(entry['archive_id'], entry['member'])])
    dependencies = [{'module': FOUNDATION,
                     'source_path': path(foundation['source']), 'source_sha256': foundation['source']['sha256'],
                     'object_path': path(foundation['object']), 'object_sha256': foundation['object']['sha256'],
                     'trace_path': path(foundation['trace']), 'trace_sha256': foundation['trace']['sha256'],
                     'acceptance': {'kind': 'canonical_report', 'receipt_sha256': foundation['acceptance']['receipt']['sha256'],
                                    'source_commit': original_report['source_commit'], 'accepted_key': key}}]
    packet_bindings = {}
    for p in PACKET.rglob('*'):
        if p.is_file() and '__pycache__' not in p.parts:
            assert p.resolve().is_relative_to(PACKET.resolve()) and not p.is_symlink()
            packet_bindings[str(p)] = sha(p)
    for p in [archive_path, identity_path, rules_path, source, audit, intake_path]: packet_bindings[str(p)] = sha(p)
    for selected_key, p in destinations.items(): packet_bindings[str(p)] = hashlib.sha256(blobs[selected_key]).hexdigest()
    return {'status': 'READY' if materialize else 'READY_FOR_CI_MATERIALIZATION',
            'native_proof_executions': 0, 'materialized': materialize,
            'selected_member_count': len(blobs), 'selected_member_bytes': sum(map(len, blobs.values())),
            'plan_sha256': sha(PLAN_PATH), 'dependencies_manifest_sha256': sha(intake_path),
            'sources': {TARGET: str(source)}, 'audit_path': str(audit), 'audit_sha256': sha(audit),
            'dependencies': dependencies, 'targets': TARGETS, 'endpoint_count': 2,
            'packet_bindings': packet_bindings, 'checker_identity': identity,
            'checker_identity_receipt_sha256': sha(identity_path)}

if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--materialize', action='store_true')
    args = parser.parse_args()
    print(json.dumps(preflight(materialize=args.materialize), indent=2))
