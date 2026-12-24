#!/usr/bin/env python3
"""Exact eight-import intake for one new module. No compiler/checker execution. Default CLI is read-only."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, shutil, tarfile, tempfile, types, zipfile

PACKET = Path(__file__).resolve().parent
REPO = PACKET.parents[3]
FOURTHCHAIN = 'P196.Prefix10176.FourthChain7114'
TARGET = 'P196.Prefix10176.SparseSeventeenAncestry'
FIFTHCHAIN = 'P196.Prefix10176.FifthChain7114'
GROWING = 'P196.Prefix10176.GrowingPredecessorFourth'
REMAINING = 'P196.Prefix10176.RemainingPredecessorFourth'
FURTHER = 'P196.Prefix10176.FurtherGrowthBound'
NINEFOURTH = 'P196.Prefix10176.NineFourth'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
TRANSPORT = 'P196.Prefix10171.Branch1279.PhysicalTransport'
TOOLCHAIN = 'leanprover/lean4:v4.19.0'
CACHE_KEY = 'lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-5b334ea028bc39250d906c2248188b7db70b8539-51659011572-1'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
INTAKE_SHA256 = 'f27e3aee4b63636608100664f8c00272ea13492cef8e416e363fd088887dccf5'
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
assert INITIAL_PLAN['expected_module_count'] == 1
assert INITIAL_PLAN['expected_endpoint_count'] == 1
assert INITIAL_PLAN['status'] in {'PENDING_FINAL_SOURCE_FREEZE', 'FROZEN_SOURCE_ONLY'}
TARGETS = [item['module'] for item in INITIAL_PLAN['modules']]
assert TARGETS == [TARGET]
assert all(len(item['endpoints']) == len(set(item['endpoints'])) == 1 for item in INITIAL_PLAN['modules'])
assert all(re.fullmatch(re.escape(item['module']) + r'\.[A-Za-z_][A-Za-z_0-9]*', n)
           for item in INITIAL_PLAN['modules'] for n in item['endpoints'])
ENDPOINTS = {item['module']: [n.removeprefix(item['module'] + '.') for n in item['endpoints']]
            for item in INITIAL_PLAN['modules']}
SOURCE_HASHES = {item['module']: item['source']['sha256'] for item in INITIAL_PLAN['modules']}

def validate_lean(rules, path, imports):
    text = path.read_text(); clean = rules.strip(text)
    assert rules.imports(text) == imports
    assert not list(rules.banned_matches(clean)) and not list(rules.meta_matches(clean))
    assert not re.search(r'^[ \t]*(?:macro|macro_rules|syntax|declare_syntax_cat)\b', clean, re.M)
    assert not re.search(r'set_option\s+(?:autoImplicit\s+true|warningAsError\s+false|Elab\.async\s+true)', clean)
    return clean

def load_selected(intake, archives):
    wanted = {}
    def add(e):
        if e is not None: wanted[(e['archive_id'], e['member'])] = e
    foundation, transport = intake['modules']
    for item in (foundation, transport):
        for kind in ('source', 'object', 'trace'): add(item[kind])
    add(foundation['acceptance']['receipt'])
    accepted = transport['acceptance']
    for kind in ('summary', 'audit_source', 'gate_plan', 'controller', 'original_runtime'): add(accepted[kind])
    for stage in accepted['successful_stages']:
        add(stage['receipt'])
        for stream in stage['streams'].values(): add(stream)
    blobs = {}
    for archive_id, archive_path in archives.items():
        selection = {k: e for k, e in wanted.items() if k[0] == archive_id}
        if archive_id == 'foundation_existing_tar':
            with tarfile.open(archive_path, 'r:gz') as archive:
                names = [m.name for m in archive.getmembers()]
                for key, e in selection.items():
                    assert names.count(key[1]) == 1
                    member = archive.getmember(key[1]); assert member.isfile() and member.size == e['bytes']
                    stream = archive.extractfile(member); assert stream is not None
                    blobs[key] = stream.read()
        else:
            with zipfile.ZipFile(archive_path) as archive:
                names = archive.namelist()
                for key, e in selection.items():
                    assert names.count(key[1]) == 1
                    member = archive.getinfo(key[1]); assert not member.is_dir() and member.file_size == e['bytes']
                    blobs[key] = archive.read(member)
        for key, e in selection.items():
            assert len(blobs[key]) == e['bytes'] and hashlib.sha256(blobs[key]).hexdigest() == e['sha256']
    assert len(blobs) == len(wanted) == 20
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

def load_accepted_ninefourth(nine, rules, original_intake, identity):
    """Read the supplied real first-gate acceptance; no reconstruction or replay."""
    assert nine['status'] == 'ACCEPTED' and nine['module'] == NINEFOURTH
    archive = relative(REPO, nine['archive']['repository_path'])
    assert archive.stat().st_size == nine['archive']['bytes']
    assert sha(archive) == nine['archive']['sha256']
    assert nine['trace'] is None and nine['accepted_key'] is None
    selected = {}
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        for name, expected in nine['members'].items():
            assert names.count(name) == 1
            member = z.getinfo(name)
            assert not member.is_dir() and member.file_size == expected['bytes']
            raw = z.read(member)
            assert hashlib.sha256(raw).hexdigest() == expected['sha256']
            selected[('ninefourth_accepted', name)] = raw
    assert len(selected) == 14
    def data(name): return selected[('ninefourth_accepted', name)]
    result = json.loads(data(nine['result_member']))
    assert result['status'] == nine['required_result_status'] == 'ONE_MODULE_THREE_ENDPOINTS_STRICT_PASS'
    assert result['source_commit'] == nine['provenance']['producing_commit']
    assert result['toolchain'] == TOOLCHAIN and result['accepted_import_count'] == 2
    assert result['new_endpoint_count'] == 3
    assert result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == 1
    assert result['old_dependency_compiles'] == result['old_dependency_replays'] == 0
    assert len(result['targets']) == 1
    target = result['targets'][0]
    assert target['module'] == NINEFOURTH and target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
    assert target['source_sha256'] == nine['source_sha256'] == hashlib.sha256(data(nine['source_member'])).hexdigest()
    assert target['object_sha256'] == nine['object_sha256'] == hashlib.sha256(data(nine['object_member'])).hexdigest()
    assert len(data(nine['object_member'])) == nine['object_bytes']
    assert hashlib.sha256(data(nine['audit_member'])).hexdigest() == nine['audit_sha256']
    assert target['endpoints'] == nine['endpoints'] and len(target['endpoints']) == 3
    assert rules.imports(data(nine['source_member']).decode()) == [TRANSPORT]
    audit = data(nine['audit_member']).decode()
    assert rules.imports(audit) == [NINEFOURTH]
    assert len(re.findall(r'^[ \t]*example\b', rules.strip(audit), re.M)) == 3
    assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', audit, re.M) == nine['endpoints']
    runtime = json.loads(data(nine['runtime_member']))
    assert runtime == result['runtime']
    assert runtime['checker_source_commit'] == identity['source_commit']
    assert runtime['checker_binary_sha256'] == identity['binary_sha256']
    assert runtime['checker_binary_bytes'] == identity['binary_bytes']
    assert runtime['checker_source_hashes'] == identity['tracked_source_sha256']
    assert runtime['checker_cache_key'] == CACHE_KEY and runtime['original_identity_receipt_sha256'] == IDENTITY_SHA256
    assert runtime['cache_builds'] == 0 and runtime['local_runtime_identity_substituted'] is False
    original_dependencies = {d['module']: d for d in result['dependencies']}
    assert set(original_dependencies) == {FOUNDATION, TRANSPORT}
    for old in original_intake['modules']:
        actual = original_dependencies[old['module']]
        for kind in ('source', 'object', 'trace'):
            expected = old[kind]['sha256'] if old[kind] else None
            assert actual[kind + '_sha256'] == expected
    assert [s['stage'] for s in target['stages']] == ['compile', 'replay', 'audit']
    stages = []
    for record in target['stages']:
        stage = record['stage']; stem = nine['stage_prefix'] + '/' + stage
        assert json.loads(data(stem + '.json')) == record
        assert record['status'] == 'PASSED' and record['returncode'] == 0 and not record.get('wall_timeout')
        assert record['object_sha256'] == nine['object_sha256'] and record['object_bytes'] == nine['object_bytes']
        assert record['input_object_sha256'] == (None if stage == 'compile' else nine['object_sha256'])
        for channel in ('stdout', 'stderr'):
            raw = data(stem + '.' + channel + '.log')
            assert len(raw) == record[channel]['bytes'] and hashlib.sha256(raw).hexdigest() == record[channel]['sha256']
        if stage == 'replay':
            assert record['command'][-1] == NINEFOURTH
            assert data(stem + '.stdout.log').decode() == 'replaying ' + NINEFOURTH + '\n'
        else:
            assert all(flag in record['command'] for flag in ('-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false'))
            pairs = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", data(stem + '.stdout.log').decode(), re.M)
            axioms = {n: [v.strip() for v in values.split(',') if v.strip()] for n, values in pairs}
            assert len(pairs) == len(axioms) == 3 and list(axioms) == nine['endpoints']
            assert axioms == record['endpoint_axioms'] and all(set(a) <= ALLOWED for a in axioms.values())
        stages.append({'stage': stage, 'member': stem + '.json', **nine['members'][stem + '.json']})
    acceptance = {'kind': 'original_target_only_receipts', 'receipt_sha256': nine['members'][nine['result_member']]['sha256'],
                  'source_commit': result['source_commit'], 'workflow_run': str(nine['provenance']['run_id']),
                  'job_id': nine['provenance']['job_id'], 'accepted_key': None,
                  'basis': 'Actual strict compile, same-object official replay and three explicit imported expected-type examples.',
                  'stage_receipts': stages}
    return selected, archive, acceptance

def load_accepted_furthergrowth(nine, rules, original_intake, identity, nine_spec):
    """Read the supplied real first-gate acceptance; no reconstruction or replay."""
    assert nine['status'] == 'ACCEPTED' and nine['module'] == FURTHER
    archive = relative(REPO, nine['archive']['repository_path'])
    assert archive.stat().st_size == nine['archive']['bytes']
    assert sha(archive) == nine['archive']['sha256']
    assert nine['trace'] is None and nine['accepted_key'] is None
    selected = {}
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        for name, expected in nine['members'].items():
            assert names.count(name) == 1
            member = z.getinfo(name)
            assert not member.is_dir() and member.file_size == expected['bytes']
            raw = z.read(member)
            assert hashlib.sha256(raw).hexdigest() == expected['sha256']
            selected[('furthergrowth_accepted', name)] = raw
    assert len(selected) == 14
    def data(name): return selected[('furthergrowth_accepted', name)]
    result = json.loads(data(nine['result_member']))
    assert result['status'] == nine['required_result_status'] == 'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS'
    assert result['source_commit'] == nine['provenance']['producing_commit']
    assert result['toolchain'] == TOOLCHAIN and result['accepted_import_count'] == 3
    assert result['new_endpoint_count'] == 1
    assert result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == 1
    assert result['old_dependency_compiles'] == result['old_dependency_replays'] == 0
    assert len(result['targets']) == 1
    target = result['targets'][0]
    assert target['module'] == FURTHER and target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
    assert target['source_sha256'] == nine['source_sha256'] == hashlib.sha256(data(nine['source_member'])).hexdigest()
    assert target['object_sha256'] == nine['object_sha256'] == hashlib.sha256(data(nine['object_member'])).hexdigest()
    assert len(data(nine['object_member'])) == nine['object_bytes']
    assert hashlib.sha256(data(nine['audit_member'])).hexdigest() == nine['audit_sha256']
    assert target['endpoints'] == nine['endpoints'] and len(target['endpoints']) == 1
    assert rules.imports(data(nine['source_member']).decode()) == [NINEFOURTH, TRANSPORT]
    audit = data(nine['audit_member']).decode()
    assert rules.imports(audit) == [FURTHER]
    assert len(re.findall(r'^[ \t]*example\b', rules.strip(audit), re.M)) == 1
    assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', audit, re.M) == nine['endpoints']
    runtime = json.loads(data(nine['runtime_member']))
    assert runtime == result['runtime']
    assert runtime['checker_source_commit'] == identity['source_commit']
    assert runtime['checker_binary_sha256'] == identity['binary_sha256']
    assert runtime['checker_binary_bytes'] == identity['binary_bytes']
    assert runtime['checker_source_hashes'] == identity['tracked_source_sha256']
    assert runtime['checker_cache_key'] == CACHE_KEY and runtime['original_identity_receipt_sha256'] == IDENTITY_SHA256
    assert runtime['cache_builds'] == 0 and runtime['local_runtime_identity_substituted'] is False
    original_dependencies = {d['module']: d for d in result['dependencies']}
    assert set(original_dependencies) == {FOUNDATION, TRANSPORT, NINEFOURTH}
    for old in original_intake['modules']:
        actual = original_dependencies[old['module']]
        for kind in ('source', 'object', 'trace'):
            expected = old[kind]['sha256'] if old[kind] else None
            assert actual[kind + '_sha256'] == expected
    reused_nine = original_dependencies[NINEFOURTH]
    assert reused_nine['source_sha256'] == nine_spec['source_sha256']
    assert reused_nine['object_sha256'] == nine_spec['object_sha256']
    assert reused_nine['trace_sha256'] is None
    assert [s['stage'] for s in target['stages']] == ['compile', 'replay', 'audit']
    stages = []
    for record in target['stages']:
        stage = record['stage']; stem = nine['stage_prefix'] + '/' + stage
        assert json.loads(data(stem + '.json')) == record
        assert record['status'] == 'PASSED' and record['returncode'] == 0 and not record.get('wall_timeout')
        assert record['object_sha256'] == nine['object_sha256'] and record['object_bytes'] == nine['object_bytes']
        assert record['input_object_sha256'] == (None if stage == 'compile' else nine['object_sha256'])
        for channel in ('stdout', 'stderr'):
            raw = data(stem + '.' + channel + '.log')
            assert len(raw) == record[channel]['bytes'] and hashlib.sha256(raw).hexdigest() == record[channel]['sha256']
        if stage == 'replay':
            assert record['command'][-1] == FURTHER
            assert data(stem + '.stdout.log').decode() == 'replaying ' + FURTHER + '\n'
        else:
            assert all(flag in record['command'] for flag in ('-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false'))
            pairs = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", data(stem + '.stdout.log').decode(), re.M)
            axioms = {n: [v.strip() for v in values.split(',') if v.strip()] for n, values in pairs}
            assert len(pairs) == len(axioms) == 1 and list(axioms) == nine['endpoints']
            assert axioms == record['endpoint_axioms'] and all(set(a) <= ALLOWED for a in axioms.values())
        stages.append({'stage': stage, 'member': stem + '.json', **nine['members'][stem + '.json']})
    acceptance = {'kind': 'original_target_only_receipts', 'receipt_sha256': nine['members'][nine['result_member']]['sha256'],
                  'source_commit': result['source_commit'], 'workflow_run': str(nine['provenance']['run_id']),
                  'job_id': nine['provenance']['job_id'], 'accepted_key': None,
                  'basis': 'Actual strict compile, same-object official replay and one explicit imported expected-type example.',
                  'stage_receipts': stages}
    return selected, archive, acceptance

def original_axiom_output(text, names):
    found = {}
    for match in re.finditer(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text.replace('\n ', ' '), re.M):
        name = match.group(1)
        if name in names:
            assert name not in found
            found[name] = [s.strip() for s in (match.group(2) or '').split(',') if s.strip()]
    assert set(found) == set(names)
    assert all(set(values) <= ALLOWED for values in found.values())
    return found


def load_accepted_fourthchain(spec, rules, original_intake, identity, nine_spec, further_spec):
    """Validate original global 2/4 producer context; select only FourthChain's 14 members."""
    assert spec['status'] == 'ACCEPTED_ORIGINAL_GLOBAL_TWO_MODULE_FOUR_ENDPOINTS'
    assert spec['module'] == FOURTHCHAIN and spec['expected_selected_members'] == 14
    assert spec['trace'] is None and spec['accepted_key'] is None
    assert spec['source_member'] == 'work/sources/P196/Prefix10176/FourthChain7114.lean'
    assert spec['object_member'] == 'work/module-objects/P196/Prefix10176/FourthChain7114.olean'
    assert spec['audit_member'] == 'work/audits/FourthChain7114Audit.lean'
    assert spec['result_member'] == 'result.json' and spec['runtime_member'] == 'runtime.json'
    assert spec['stage_prefix'] == '01-FourthChain7114'
    assert spec['endpoints'] == [FOURTHCHAIN + '.physical_fourth_chain_correlations',
                                 FOURTHCHAIN + '.canonical_orbit_fourth_chain_correlations']
    provenance = spec['provenance']
    assert re.fullmatch(r'[0-9a-f]{40}', provenance['producing_commit'])
    assert all(isinstance(provenance[k], int) and provenance[k] > 0
               for k in ('run_id', 'job_id', 'artifact_id', 'original_artifact_bytes'))
    assert re.fullmatch(r'[0-9a-f]{64}', provenance['original_artifact_sha256'])
    archive = relative(REPO, spec['archive']['repository_path'])
    assert archive.stat().st_size == spec['archive']['bytes']
    assert sha(archive) == spec['archive']['sha256']
    names = {spec[k] for k in ('source_member', 'object_member', 'audit_member', 'result_member', 'runtime_member')}
    names.update(spec['stage_prefix'] + '/' + stage + suffix
                 for stage in ('compile', 'replay', 'audit')
                 for suffix in ('.json', '.stdout.log', '.stderr.log'))
    assert len(names) == 14 and set(spec['members']) == names
    selected = {}
    with zipfile.ZipFile(archive) as z:
        all_names = z.namelist()
        for name, expected in spec['members'].items():
            assert all_names.count(name) == 1
            member = z.getinfo(name)
            assert not member.is_dir() and member.file_size == expected['bytes']
            raw = z.read(member)
            assert hashlib.sha256(raw).hexdigest() == expected['sha256']
            selected[('fourthchain_accepted', name)] = raw
    assert len(selected) == 14
    def data(name): return selected[('fourthchain_accepted', name)]
    result = json.loads(data(spec['result_member']))
    context = spec['producer_context']
    assert result['status'] == context['required_result_status'] == 'TWO_MODULE_FOUR_ENDPOINTS_STRICT_PASS'
    assert result['source_commit'] == provenance['producing_commit']
    assert result['toolchain'] == TOOLCHAIN and result['accepted_import_count'] == 4
    assert result['new_endpoint_count'] == 4
    assert result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == 2
    assert result['old_dependency_compiles'] == result['old_dependency_replays'] == 0
    assert context['ordered_targets'] == [FOURTHCHAIN, 'P196.Prefix10176.GrowingPredecessorFourth']
    assert [target['module'] for target in result['targets']] == context['ordered_targets']
    assert set(context['targets']) == set(context['ordered_targets'])
    for producer_target in result['targets']:
        expected = context['targets'][producer_target['module']]
        assert producer_target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
        assert producer_target['source_sha256'] == expected['source_sha256']
        assert producer_target['object_sha256'] == expected['object_sha256']
        assert producer_target['endpoints'] == expected['endpoints'] and len(expected['endpoints']) == 2
        assert [stage['stage'] for stage in producer_target['stages']] == ['compile', 'replay', 'audit']
        for record in producer_target['stages']:
            assert record['status'] == 'PASSED' and record['returncode'] == 0 and not record.get('wall_timeout')
            assert record['object_sha256'] == expected['object_sha256']
            assert record['object_bytes'] == expected['object_bytes']
            assert record['input_object_sha256'] == (None if record['stage'] == 'compile' else expected['object_sha256'])
            if record['stage'] != 'replay':
                assert set(record['endpoint_axioms']) == set(expected['endpoints'])
                assert all(set(values) <= ALLOWED for values in record['endpoint_axioms'].values())
    target = result['targets'][0]
    assert target['module'] == FOURTHCHAIN and target['endpoints'] == spec['endpoints']
    assert target['source_sha256'] == spec['source_sha256'] == hashlib.sha256(data(spec['source_member'])).hexdigest()
    assert target['object_sha256'] == spec['object_sha256'] == hashlib.sha256(data(spec['object_member'])).hexdigest()
    assert len(data(spec['object_member'])) == spec['object_bytes']
    assert hashlib.sha256(data(spec['audit_member'])).hexdigest() == spec['audit_sha256']
    assert rules.imports(data(spec['source_member']).decode()) == [FURTHER]
    audit = data(spec['audit_member']).decode()
    assert rules.imports(audit) == [FOURTHCHAIN]
    assert len(re.findall(r'^[ \t]*example\b', rules.strip(audit), re.M)) == 2
    assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', rules.strip(audit), re.M) == spec['endpoints']
    runtime = json.loads(data(spec['runtime_member']))
    assert runtime == result['runtime']
    assert runtime['checker_source_commit'] == identity['source_commit']
    assert runtime['checker_binary_sha256'] == identity['binary_sha256']
    assert runtime['checker_binary_bytes'] == identity['binary_bytes']
    assert runtime['checker_source_hashes'] == identity['tracked_source_sha256']
    assert runtime['checker_cache_key'] == CACHE_KEY
    assert runtime['original_identity_receipt_sha256'] == IDENTITY_SHA256
    assert runtime['cache_builds'] == 0 and runtime['local_runtime_identity_substituted'] is False
    assert runtime['toolchain'] == TOOLCHAIN
    original_dependencies = {item['module']: item for item in result['dependencies']}
    assert len(result['dependencies']) == len(original_dependencies) == 4
    assert set(original_dependencies) == set(context['accepted_import_pins']) == {
        FOUNDATION, TRANSPORT, 'P196.Prefix10176.NineFourth', 'P196.Prefix10176.FurtherGrowthBound'}
    for module, expected in context['accepted_import_pins'].items():
        actual = original_dependencies[module]
        for field in ('source_sha256', 'object_sha256', 'trace_sha256'):
            assert actual[field] == expected[field]
    for old in original_intake['modules']:
        actual = original_dependencies[old['module']]
        for kind in ('source', 'object', 'trace'):
            assert actual[kind + '_sha256'] == (old[kind]['sha256'] if old[kind] else None)
    for reused in (nine_spec, further_spec):
        actual = original_dependencies[reused['module']]
        assert actual['source_sha256'] == reused['source_sha256']
        assert actual['object_sha256'] == reused['object_sha256']
        assert actual['trace_sha256'] is None
    stages = []
    for record in target['stages']:
        stage = record['stage']; stem = spec['stage_prefix'] + '/' + stage
        assert json.loads(data(stem + '.json')) == record
        for channel in ('stdout', 'stderr'):
            raw = data(stem + '.' + channel + '.log')
            assert len(raw) == record[channel]['bytes'] and hashlib.sha256(raw).hexdigest() == record[channel]['sha256']
        if stage == 'replay':
            assert record['command'][-2:] == ['-v', FOURTHCHAIN]
            assert data(stem + '.stdout.log').decode() == 'replaying ' + FOURTHCHAIN + '\n'
        else:
            assert all(flag in record['command'] for flag in (
                '-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false'))
            output = data(stem + '.stdout.log').decode() + data(stem + '.stderr.log').decode()
            assert original_axiom_output(output, spec['endpoints']) == record['endpoint_axioms']
        stages.append({'stage': stage, 'member': stem + '.json', **spec['members'][stem + '.json']})
    acceptance = {
        'kind': 'original_fourthchain_target_with_global_producer_context',
        'receipt_sha256': spec['members'][spec['result_member']]['sha256'],
        'source_commit': result['source_commit'], 'workflow_run': str(provenance['run_id']),
        'job_id': provenance['job_id'], 'artifact_id': provenance['artifact_id'],
        'accepted_key': None, 'stage_receipts': stages,
        'producer_module_count': 2, 'producer_endpoint_count': 4, 'producer_import_count': 4,
        'selected_member_count': 14,
        'basis': 'Original global 2/4 success context; FourthChain source/object/full audit plus its three raw successful stages. No FourthChain trace exists.'}
    return selected, archive, acceptance


def load_original_single_target(spec, rules, identity, module, archive_id,
                                endpoints, required_status, expected_pins, direct_imports):
    """Read original 1-target context and its 14 immutable members; no native execution."""
    assert spec['status'] == 'ACCEPTED_ORIGINAL_SINGLE_TARGET'
    assert spec['module'] == module and spec['expected_selected_members'] == 14
    assert spec['trace'] is None and spec['accepted_key'] is None
    assert spec['endpoints'] == endpoints
    short = module.rsplit('.', 1)[1]
    assert spec['source_member'] == 'work/sources/' + module.replace('.', '/') + '.lean'
    assert spec['object_member'] == 'work/module-objects/' + module.replace('.', '/') + '.olean'
    assert spec['audit_member'] == 'work/audits/' + short + 'Audit.lean'
    assert spec['result_member'] == 'result.json' and spec['runtime_member'] == 'runtime.json'
    assert spec['stage_prefix'] == '01-' + short
    provenance = spec['provenance']
    assert re.fullmatch(r'[0-9a-f]{40}', provenance['producing_commit'])
    assert all(isinstance(provenance[k], int) and provenance[k] > 0
               for k in ('run_id', 'job_id', 'artifact_id', 'original_artifact_bytes'))
    assert re.fullmatch(r'[0-9a-f]{64}', provenance['original_artifact_sha256'])
    archive = relative(REPO, spec['archive']['repository_path'])
    assert archive.stat().st_size == spec['archive']['bytes']
    assert sha(archive) == spec['archive']['sha256']
    names = {spec[k] for k in ('source_member', 'object_member', 'audit_member', 'result_member', 'runtime_member')}
    names.update(spec['stage_prefix'] + '/' + stage + suffix
                 for stage in ('compile', 'replay', 'audit')
                 for suffix in ('.json', '.stdout.log', '.stderr.log'))
    assert len(names) == 14 and set(spec['members']) == names
    selected = {}
    with zipfile.ZipFile(archive) as z:
        all_names = z.namelist()
        for name, expected in spec['members'].items():
            assert all_names.count(name) == 1
            member = z.getinfo(name)
            assert not member.is_dir() and member.file_size == expected['bytes']
            raw = z.read(member)
            assert hashlib.sha256(raw).hexdigest() == expected['sha256']
            selected[(archive_id, name)] = raw
    assert len(selected) == 14
    def data(name): return selected[(archive_id, name)]
    result = json.loads(data(spec['result_member']))
    context = spec['producer_context']
    assert result['status'] == context['required_result_status'] == required_status
    assert result['source_commit'] == provenance['producing_commit']
    assert result['toolchain'] == TOOLCHAIN
    assert context['module_count'] == len(result['targets']) == 1
    assert result['accepted_import_count'] == context['accepted_import_count'] == len(expected_pins)
    assert result['new_endpoint_count'] == context['endpoint_count'] == len(endpoints)
    assert result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == 1
    assert result['old_dependency_compiles'] == result['old_dependency_replays'] == 0
    assert context['ordered_targets'] == [module]
    assert [item['module'] for item in result['targets']] == [module]
    assert context['accepted_import_pins'] == expected_pins
    target = result['targets'][0]
    assert target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
    assert target['module'] == module and target['endpoints'] == endpoints
    assert target['source_sha256'] == spec['source_sha256'] == hashlib.sha256(data(spec['source_member'])).hexdigest()
    assert target['object_sha256'] == spec['object_sha256'] == hashlib.sha256(data(spec['object_member'])).hexdigest()
    assert len(data(spec['object_member'])) == spec['object_bytes']
    assert hashlib.sha256(data(spec['audit_member'])).hexdigest() == spec['audit_sha256']
    assert rules.imports(data(spec['source_member']).decode()) == direct_imports
    audit = data(spec['audit_member']).decode()
    assert rules.imports(audit) == [module]
    clean = rules.strip(audit)
    assert len(re.findall(r'^[ \t]*example\b', clean, re.M)) == len(endpoints)
    assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', clean, re.M) == endpoints
    runtime = json.loads(data(spec['runtime_member']))
    assert runtime == result['runtime']
    assert runtime['checker_source_commit'] == identity['source_commit']
    assert runtime['checker_binary_sha256'] == identity['binary_sha256']
    assert runtime['checker_binary_bytes'] == identity['binary_bytes']
    assert runtime['checker_source_hashes'] == identity['tracked_source_sha256']
    assert runtime['checker_cache_key'] == CACHE_KEY
    assert runtime['original_identity_receipt_sha256'] == IDENTITY_SHA256
    assert runtime['cache_builds'] == 0 and runtime['local_runtime_identity_substituted'] is False
    assert runtime['toolchain'] == TOOLCHAIN
    dependencies = {item['module']: item for item in result['dependencies']}
    assert len(result['dependencies']) == len(dependencies) == len(expected_pins)
    assert set(dependencies) == set(expected_pins)
    for old_module, expected in expected_pins.items():
        actual = dependencies[old_module]
        for field in ('source_sha256', 'object_sha256', 'trace_sha256'):
            assert actual[field] == expected[field]
        if expected['trace_sha256'] is None:
            assert actual['trace_path'] is None
            assert actual['acceptance']['accepted_key'] is None
    assert [record['stage'] for record in target['stages']] == ['compile', 'replay', 'audit']
    stages = []
    for record in target['stages']:
        stage = record['stage']; stem = spec['stage_prefix'] + '/' + stage
        assert json.loads(data(stem + '.json')) == record
        assert record['status'] == 'PASSED' and record['returncode'] == 0 and not record.get('wall_timeout')
        assert record['object_sha256'] == spec['object_sha256'] and record['object_bytes'] == spec['object_bytes']
        assert record['input_object_sha256'] == (None if stage == 'compile' else spec['object_sha256'])
        for channel in ('stdout', 'stderr'):
            raw = data(stem + '.' + channel + '.log')
            assert len(raw) == record[channel]['bytes'] and hashlib.sha256(raw).hexdigest() == record[channel]['sha256']
        if stage == 'replay':
            assert record['command'][-2:] == ['-v', module]
            assert data(stem + '.stdout.log').decode() == 'replaying ' + module + '\n'
        else:
            assert all(flag in record['command'] for flag in (
                '-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false'))
            assert '-R' in record['command']
            output = data(stem + '.stdout.log').decode() + data(stem + '.stderr.log').decode()
            assert original_axiom_output(output, endpoints) == record['endpoint_axioms']
        stages.append({'stage': stage, 'member': stem + '.json', **spec['members'][stem + '.json']})
    acceptance = {
        'kind': 'original_single_target_with_producer_context',
        'receipt_sha256': spec['members'][spec['result_member']]['sha256'],
        'source_commit': result['source_commit'], 'workflow_run': str(provenance['run_id']),
        'job_id': provenance['job_id'], 'artifact_id': provenance['artifact_id'],
        'accepted_key': None, 'stage_receipts': stages,
        'producer_module_count': 1, 'producer_endpoint_count': len(endpoints),
        'producer_import_count': len(expected_pins), 'selected_member_count': 14,
        'basis': 'Original source/object/full audit, runtime, global result and three raw successful stages. No reconstructed trace or acceptance key.'}
    return selected, archive, acceptance


def load_accepted_fifthchain(spec, rules, original_intake, identity, nine_spec, further_spec, fourth_spec):
    pins = {item['module']: {kind + '_sha256': item[kind]['sha256'] if item[kind] else None
                            for kind in ('source', 'object', 'trace')}
            for item in original_intake['modules']}
    for reused in (nine_spec, further_spec, fourth_spec):
        pins[reused['module']] = {key: reused[key] for key in ('source_sha256', 'object_sha256')}
        pins[reused['module']]['trace_sha256'] = None
    assert set(pins) == {FOUNDATION, TRANSPORT, NINEFOURTH, FURTHER, FOURTHCHAIN}
    return load_original_single_target(spec, rules, identity, FIFTHCHAIN, 'fifthchain_accepted',
        [FIFTHCHAIN + '.physical_fifth_chain_correlations'], 'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS', pins, [FOURTHCHAIN])


def load_accepted_remaining(spec, rules, original_intake, identity, growing_spec):
    pins = {item['module']: {kind + '_sha256': item[kind]['sha256'] if item[kind] else None
                            for kind in ('source', 'object', 'trace')}
            for item in original_intake['modules']}
    pins[GROWING] = {key: growing_spec[key] for key in ('source_sha256', 'object_sha256')}
    pins[GROWING]['trace_sha256'] = None
    assert set(pins) == {FOUNDATION, TRANSPORT, GROWING}
    return load_original_single_target(spec, rules, identity, REMAINING, 'remaining_accepted',
        [REMAINING + '.physical_6314_predecessor_fourth_cases', REMAINING + '.physical_689_predecessor_fourth_cases'],
        'ONE_MODULE_TWO_ENDPOINTS_STRICT_PASS', pins, [GROWING])


def load_accepted_growing(spec, rules, original_intake, identity):
    """Validate original global 2/4 producer context; select only Growing's 14 members."""
    assert spec['status'] == 'ACCEPTED_ORIGINAL_GLOBAL_TWO_MODULE_FOUR_ENDPOINTS'
    assert spec['module'] == GROWING and spec['expected_selected_members'] == 14
    assert spec['trace'] is None and spec['accepted_key'] is None
    assert spec['source_member'] == 'work/sources/P196/Prefix10176/GrowingPredecessorFourth.lean'
    assert spec['object_member'] == 'work/module-objects/P196/Prefix10176/GrowingPredecessorFourth.olean'
    assert spec['audit_member'] == 'work/audits/GrowingPredecessorFourthAudit.lean'
    assert spec['result_member'] == 'result.json' and spec['runtime_member'] == 'runtime.json'
    assert spec['stage_prefix'] == '02-GrowingPredecessorFourth'
    assert spec['endpoints'] == [GROWING + '.physical_growth_fourth_cases',
                                 GROWING + '.physical_nongrowth_growth_fourth_cases']
    provenance = spec['provenance']
    assert re.fullmatch(r'[0-9a-f]{40}', provenance['producing_commit'])
    assert all(isinstance(provenance[k], int) and provenance[k] > 0
               for k in ('run_id', 'job_id', 'artifact_id', 'original_artifact_bytes'))
    assert re.fullmatch(r'[0-9a-f]{64}', provenance['original_artifact_sha256'])
    archive = relative(REPO, spec['archive']['repository_path'])
    assert archive.stat().st_size == spec['archive']['bytes']
    assert sha(archive) == spec['archive']['sha256']
    names = {spec[k] for k in ('source_member', 'object_member', 'audit_member', 'result_member', 'runtime_member')}
    names.update(spec['stage_prefix'] + '/' + stage + suffix
                 for stage in ('compile', 'replay', 'audit')
                 for suffix in ('.json', '.stdout.log', '.stderr.log'))
    assert len(names) == 14 and set(spec['members']) == names
    selected = {}
    with zipfile.ZipFile(archive) as z:
        all_names = z.namelist()
        for name, expected in spec['members'].items():
            assert all_names.count(name) == 1
            member = z.getinfo(name)
            assert not member.is_dir() and member.file_size == expected['bytes']
            raw = z.read(member)
            assert hashlib.sha256(raw).hexdigest() == expected['sha256']
            selected[('growing_accepted', name)] = raw
    assert len(selected) == 14
    def data(name): return selected[('growing_accepted', name)]
    result = json.loads(data(spec['result_member']))
    context = spec['producer_context']
    assert result['status'] == context['required_result_status'] == 'TWO_MODULE_FOUR_ENDPOINTS_STRICT_PASS'
    assert result['source_commit'] == provenance['producing_commit']
    assert result['toolchain'] == TOOLCHAIN and result['accepted_import_count'] == 4
    assert result['new_endpoint_count'] == 4
    assert result['new_compiles'] == result['new_replays'] == result['new_imported_audits'] == 2
    assert result['old_dependency_compiles'] == result['old_dependency_replays'] == 0
    assert context['ordered_targets'] == ['P196.Prefix10176.FourthChain7114', GROWING]
    assert [target['module'] for target in result['targets']] == context['ordered_targets']
    assert set(context['targets']) == set(context['ordered_targets'])
    for producer_target in result['targets']:
        expected = context['targets'][producer_target['module']]
        assert producer_target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS'
        assert producer_target['source_sha256'] == expected['source_sha256']
        assert producer_target['object_sha256'] == expected['object_sha256']
        assert producer_target['endpoints'] == expected['endpoints'] and len(expected['endpoints']) == 2
        assert [stage['stage'] for stage in producer_target['stages']] == ['compile', 'replay', 'audit']
        for record in producer_target['stages']:
            assert record['status'] == 'PASSED' and record['returncode'] == 0 and not record.get('wall_timeout')
            assert record['object_sha256'] == expected['object_sha256']
            assert record['object_bytes'] == expected['object_bytes']
            assert record['input_object_sha256'] == (None if record['stage'] == 'compile' else expected['object_sha256'])
            if record['stage'] != 'replay':
                assert set(record['endpoint_axioms']) == set(expected['endpoints'])
                assert all(set(values) <= ALLOWED for values in record['endpoint_axioms'].values())
    target = result['targets'][1]
    assert target['module'] == GROWING and target['endpoints'] == spec['endpoints']
    assert target['source_sha256'] == spec['source_sha256'] == hashlib.sha256(data(spec['source_member'])).hexdigest()
    assert target['object_sha256'] == spec['object_sha256'] == hashlib.sha256(data(spec['object_member'])).hexdigest()
    assert len(data(spec['object_member'])) == spec['object_bytes']
    assert hashlib.sha256(data(spec['audit_member'])).hexdigest() == spec['audit_sha256']
    assert rules.imports(data(spec['source_member']).decode()) == [TRANSPORT]
    audit = data(spec['audit_member']).decode()
    assert rules.imports(audit) == [GROWING]
    assert len(re.findall(r'^[ \t]*example\b', rules.strip(audit), re.M)) == 2
    assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', rules.strip(audit), re.M) == spec['endpoints']
    runtime = json.loads(data(spec['runtime_member']))
    assert runtime == result['runtime']
    assert runtime['checker_source_commit'] == identity['source_commit']
    assert runtime['checker_binary_sha256'] == identity['binary_sha256']
    assert runtime['checker_binary_bytes'] == identity['binary_bytes']
    assert runtime['checker_source_hashes'] == identity['tracked_source_sha256']
    assert runtime['checker_cache_key'] == CACHE_KEY
    assert runtime['original_identity_receipt_sha256'] == IDENTITY_SHA256
    assert runtime['cache_builds'] == 0 and runtime['local_runtime_identity_substituted'] is False
    assert runtime['toolchain'] == TOOLCHAIN
    original_dependencies = {item['module']: item for item in result['dependencies']}
    assert len(result['dependencies']) == len(original_dependencies) == 4
    assert set(original_dependencies) == set(context['accepted_import_pins']) == {
        FOUNDATION, TRANSPORT, 'P196.Prefix10176.NineFourth', 'P196.Prefix10176.FurtherGrowthBound'}
    for module, expected in context['accepted_import_pins'].items():
        actual = original_dependencies[module]
        for field in ('source_sha256', 'object_sha256', 'trace_sha256'):
            assert actual[field] == expected[field]
    for old in original_intake['modules']:
        actual = original_dependencies[old['module']]
        for kind in ('source', 'object', 'trace'):
            assert actual[kind + '_sha256'] == (old[kind]['sha256'] if old[kind] else None)
    stages = []
    for record in target['stages']:
        stage = record['stage']; stem = spec['stage_prefix'] + '/' + stage
        assert json.loads(data(stem + '.json')) == record
        for channel in ('stdout', 'stderr'):
            raw = data(stem + '.' + channel + '.log')
            assert len(raw) == record[channel]['bytes'] and hashlib.sha256(raw).hexdigest() == record[channel]['sha256']
        if stage == 'replay':
            assert record['command'][-2:] == ['-v', GROWING]
            assert data(stem + '.stdout.log').decode() == 'replaying ' + GROWING + '\n'
        else:
            assert all(flag in record['command'] for flag in (
                '-j1', '-s65536', '-DwarningAsError=true', '-DautoImplicit=false', '-DElab.async=false'))
            output = data(stem + '.stdout.log').decode() + data(stem + '.stderr.log').decode()
            assert original_axiom_output(output, spec['endpoints']) == record['endpoint_axioms']
        stages.append({'stage': stage, 'member': stem + '.json', **spec['members'][stem + '.json']})
    acceptance = {
        'kind': 'original_growing_target_with_global_producer_context',
        'receipt_sha256': spec['members'][spec['result_member']]['sha256'],
        'source_commit': result['source_commit'], 'workflow_run': str(provenance['run_id']),
        'job_id': provenance['job_id'], 'artifact_id': provenance['artifact_id'],
        'accepted_key': None, 'stage_receipts': stages,
        'producer_module_count': 2, 'producer_endpoint_count': 4, 'producer_import_count': 4,
        'selected_member_count': 14,
        'basis': 'Original global 2/4 success context; Growing source/object/full audit plus its three raw successful stages. No Growing trace exists.'}
    return selected, archive, acceptance


def preflight(materialize=True):
    assert sha(PLAN_PATH) == INITIAL_PLAN_SHA256, 'plan changed after import'
    plan = read(PLAN_PATH)
    assert plan['status'] == 'FROZEN_SOURCE_ONLY' and plan['toolchain'] == TOOLCHAIN
    intake_path = bound(REPO, plan['dependency_intake']); assert sha(intake_path) == INTAKE_SHA256
    intake = read(intake_path)
    assert intake['accepted_project_module_count'] == 2
    assert [m['module'] for m in intake['modules']] == [FOUNDATION, TRANSPORT]
    archives = {}
    for name in ('foundation_existing_tar', 'transport_portable'):
        spec = intake['archives'][name]; p = relative(REPO, spec['repository_path'])
        assert p.stat().st_size == spec['bytes'] and sha(p) == spec['sha256']
        archives[name] = p
    identity_path = relative(REPO, OLD_PACKET + 'producing-checker-identity.json')
    rules_path = relative(REPO, OLD_PACKET + 'lean_source.py')
    assert sha(identity_path) == IDENTITY_SHA256 and sha(rules_path) == RULES_SHA256
    identity = read(identity_path)
    assert identity['cache_key'] == CACHE_KEY
    assert identity['source_commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
    assert identity['binary_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    assert identity['binary_bytes'] == 154840392 and identity['tracked_changes'] == []
    assert identity['local_runtime_identity_substituted'] is False
    # The pinned helper contains lexical checks only; in-memory loading avoids
    # creating __pycache__ files inside its existing accepted packet.
    rules = types.ModuleType('p196_original_lean_rules')
    exec(compile(rules_path.read_text(), str(rules_path), 'exec'), rules.__dict__)
    sources, audits, audit_hashes = {}, {}, {}
    assert plan['expected_module_count'] == 1 and plan['expected_endpoint_count'] == 1
    for item in plan['modules']:
        target = item['module']; names = item['endpoints']
        source = bound(REPO, item['source']); audit = bound(REPO, item['audit'])
        assert source.stat().st_size == item['source']['bytes']
        assert audit.stat().st_size == item['audit']['bytes']
        assert item['direct_imports'] == [FIFTHCHAIN, REMAINING]
        source_clean = validate_lean(rules, source, item['direct_imports'])
        audit_clean = validate_lean(rules, audit, [target])
        source_prints = re.findall(r'^[ \t]*#print axioms\s+(\S+)', source_clean, re.M)
        assert [n if n.startswith(target + '.') else target + '.' + n for n in source_prints] == names
        assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', audit_clean, re.M) == names
        checks = re.findall(r'^[ \t]*#check\s+@?(\S+)', audit_clean, re.M)
        assert checks == [] or checks == names
        assert len(re.findall(r'^[ \t]*example\b', audit_clean, re.M)) == 1
        application = r':=\s*(?:@\s*|by\s+exact\s+@?)(' + re.escape(target) + r'\.[A-Za-z_][A-Za-z_0-9]*)\b'
        assert re.findall(application, audit_clean) == names
        sources[target], audits[target], audit_hashes[target] = source, audit, sha(audit)
    blobs = load_selected(intake, archives)
    def data(entry): return blobs[(entry['archive_id'], entry['member'])]
    foundation, transport = intake['modules']
    assert rules.imports(data(foundation['source']).decode()) == ['Std']
    assert rules.imports(data(transport['source']).decode()) == [FOUNDATION]
    original_report = json.loads(data(foundation['acceptance']['receipt']))
    key = hashlib.sha256(TOOLCHAIN.encode() + data(foundation['object']) + data(foundation['trace'])).hexdigest()
    assert original_report['status'] == 'passed' and original_report['errors'] == []
    assert original_report['toolchain'] == TOOLCHAIN
    assert original_report['source_commit'] == '92af573a93dc23479019fd189ca711318fb086a1'
    assert original_report['source_modules_sha256'][FOUNDATION] == foundation['source']['sha256']
    replay = original_report['phases']['kernel_replay']; assert replay['status'] == 'passed'
    assert replay['accepted_module_keys'][FOUNDATION] == key == foundation['acceptance']['accepted_key']
    accepted = transport['acceptance']; summary = json.loads(data(accepted['summary']))
    assert summary['status'] == 'PASSED_TARGET_ONLY' and summary['source_commit'] == accepted['producing_commit']
    matches = [t for t in summary['targets'] if t['module'] == TRANSPORT]
    assert len(matches) == 1 and matches[0] == accepted['summary_target_record']
    target = matches[0]; assert target['status'] == 'PASSED'
    assert target['source_sha256'] == transport['source']['sha256']
    assert target['object_sha256'] == transport['object']['sha256']
    assert transport['trace'] is None and transport['accepted_key'] is None
    assert [s['stage'] for s in accepted['successful_stages']] == ['compile', 'replay', 'audit']
    for stage in accepted['successful_stages']:
        record = json.loads(data(stage['receipt']))
        assert record == stage['original_record'] and record['returncode'] == 0
        for channel, stream in stage['streams'].items():
            assert hashlib.sha256(data(stream)).hexdigest() == record[channel + '_sha256']
        if stage['stage'] == 'replay':
            assert record['command'][-1] == TRANSPORT
            assert data(stage['streams']['stdout']).decode() == 'replaying ' + TRANSPORT + '\n'
        if stage['stage'] == 'audit':
            pairs = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", data(stage['streams']['stdout']).decode(), re.M)
            axioms = {n: [v.strip() for v in a.split(',') if v.strip()] for n, a in pairs}
            assert len(pairs) == len(axioms) == 9 and axioms == target['axioms']
            assert all(set(a) <= ALLOWED for a in axioms.values())
    original_audit = data(accepted['audit_source']).decode()
    assert rules.imports(original_audit) == [TRANSPORT]
    assert len(re.findall(r'^[ \t]*example\b', rules.strip(original_audit), re.M)) == 9
    nine_path = bound(PACKET, plan['ninefourth_intake']); nine = read(nine_path)
    nine_blobs, nine_archive, nine_acceptance = load_accepted_ninefourth(nine, rules, intake, identity)
    blobs.update(nine_blobs); archives['ninefourth_accepted'] = nine_archive
    assert len(blobs) == 34
    further_path = bound(PACKET, plan['furthergrowth_intake']); further = read(further_path)
    further_blobs, further_archive, further_acceptance = load_accepted_furthergrowth(further, rules, intake, identity, nine)
    blobs.update(further_blobs); archives['furthergrowth_accepted'] = further_archive
    assert len(blobs) == 48
    fourth_path = bound(PACKET, plan['fourthchain_intake']); fourth = read(fourth_path)
    fourth_blobs, fourth_archive, fourth_acceptance = load_accepted_fourthchain(fourth, rules, intake, identity, nine, further)
    blobs.update(fourth_blobs); archives['fourthchain_accepted'] = fourth_archive
    assert len(blobs) == 62
    fifth_path = bound(PACKET, plan['fifthchain_intake']); fifth = read(fifth_path)
    fifth_blobs, fifth_archive, fifth_acceptance = load_accepted_fifthchain(
        fifth, rules, intake, identity, nine, further, fourth)
    blobs.update(fifth_blobs); archives['fifthchain_accepted'] = fifth_archive
    assert len(blobs) == 76
    growing_path = bound(PACKET, plan['growing_intake']); growing = read(growing_path)
    growing_blobs, growing_archive, growing_acceptance = load_accepted_growing(growing, rules, intake, identity)
    assert growing_archive.resolve() == fourth_archive.resolve()
    for member in ('result.json', 'runtime.json'):
        assert growing_blobs[('growing_accepted', member)] == fourth_blobs[('fourthchain_accepted', member)]
        assert growing['members'][member] == fourth['members'][member]
    blobs.update(growing_blobs); archives['growing_accepted'] = growing_archive
    assert len(blobs) == 90
    remaining_path = bound(PACKET, plan['remaining_intake']); remaining = read(remaining_path)
    remaining_blobs, remaining_archive, remaining_acceptance = load_accepted_remaining(
        remaining, rules, intake, identity, growing)
    blobs.update(remaining_blobs); archives['remaining_accepted'] = remaining_archive
    assert len(blobs) == plan['selected_logical_binding_count'] == 104
    physical, aliases = {}, {}
    for (archive_id, member), raw in blobs.items():
        pair = (str(archives[archive_id].resolve()), member)
        if pair in physical: assert physical[pair] == raw
        physical[pair] = raw
        aliases.setdefault(pair, []).append(archive_id)
    assert len(physical) == plan['selected_unique_archive_member_count'] == 102
    overlaps = [{'archive_path': pair[0], 'member': pair[1], 'aliases': sorted(ids),
                 'bytes': len(physical[pair]), 'sha256': hashlib.sha256(physical[pair]).hexdigest()}
                for pair, ids in sorted(aliases.items()) if len(ids) > 1]
    assert len(overlaps) == 2
    assert {entry['member'] for entry in overlaps} == {'result.json', 'runtime.json'}
    assert all(entry['aliases'] == ['fourthchain_accepted', 'growing_accepted'] for entry in overlaps)
    destinations = materialize_selected(blobs, materialize)
    def path(entry): return str(destinations[(entry['archive_id'], entry['member'])])
    dependencies = []
    for item in (foundation, transport):
        if item['module'] == FOUNDATION:
            acceptance = {'kind': 'canonical_report', 'receipt_sha256': item['acceptance']['receipt']['sha256'],
                          'source_commit': original_report['source_commit'], 'accepted_key': key}
        else:
            acceptance = {'kind': 'original_target_only_receipts', 'receipt_sha256': accepted['summary']['sha256'],
                          'source_commit': accepted['producing_commit'], 'workflow_run': str(accepted['run_id']),
                          'job_id': accepted['job_id'], 'accepted_key': None,
                          'basis': 'Original strict compile, same-object replay and explicit imported audit; no Transport trace exists.',
                          'stage_receipts': [s['receipt'] for s in accepted['successful_stages']]}
        dependencies.append({'module': item['module'], 'source_path': path(item['source']),
                             'source_sha256': item['source']['sha256'], 'object_path': path(item['object']),
                             'object_sha256': item['object']['sha256'],
                             'trace_path': path(item['trace']) if item['trace'] else None,
                             'trace_sha256': item['trace']['sha256'] if item['trace'] else None,
                             'acceptance': acceptance})
    dependencies.append({'module': NINEFOURTH,
                         'source_path': str(destinations[('ninefourth_accepted', nine['source_member'])]),
                         'source_sha256': nine['source_sha256'],
                         'object_path': str(destinations[('ninefourth_accepted', nine['object_member'])]),
                         'object_sha256': nine['object_sha256'], 'trace_path': None, 'trace_sha256': None,
                         'acceptance': nine_acceptance})
    assert len(dependencies) == 3
    dependencies.append({'module': FURTHER,
                         'source_path': str(destinations[('furthergrowth_accepted', further['source_member'])]),
                         'source_sha256': further['source_sha256'],
                         'object_path': str(destinations[('furthergrowth_accepted', further['object_member'])]),
                         'object_sha256': further['object_sha256'], 'trace_path': None, 'trace_sha256': None,
                         'acceptance': further_acceptance})
    assert len(dependencies) == 4
    dependencies.append({'module': FOURTHCHAIN,
                         'source_path': str(destinations[('fourthchain_accepted', fourth['source_member'])]),
                         'source_sha256': fourth['source_sha256'],
                         'object_path': str(destinations[('fourthchain_accepted', fourth['object_member'])]),
                         'object_sha256': fourth['object_sha256'], 'trace_path': None, 'trace_sha256': None,
                         'acceptance': fourth_acceptance})
    assert len(dependencies) == 5
    assert [item['module'] for item in dependencies] == [FOUNDATION, TRANSPORT, NINEFOURTH, FURTHER, FOURTHCHAIN]
    for module, archive_id, spec, acceptance in (
            (FIFTHCHAIN, 'fifthchain_accepted', fifth, fifth_acceptance),
            (GROWING, 'growing_accepted', growing, growing_acceptance),
            (REMAINING, 'remaining_accepted', remaining, remaining_acceptance)):
        dependencies.append({'module': module,
                             'source_path': str(destinations[(archive_id, spec['source_member'])]),
                             'source_sha256': spec['source_sha256'],
                             'object_path': str(destinations[(archive_id, spec['object_member'])]),
                             'object_sha256': spec['object_sha256'], 'trace_path': None, 'trace_sha256': None,
                             'acceptance': acceptance})
    assert len(dependencies) == 8
    assert [item['module'] for item in dependencies] == plan['accepted_project_modules'] == [
        FOUNDATION, TRANSPORT, NINEFOURTH, FURTHER, FOURTHCHAIN, FIFTHCHAIN, GROWING, REMAINING]
    packet_bindings = {}
    for p in PACKET.rglob('*'):
        if p.is_file() and '__pycache__' not in p.parts:
            assert p.resolve().is_relative_to(PACKET.resolve()) and not p.is_symlink()
            packet_bindings[str(p)] = sha(p)
    for p in [*archives.values(), identity_path, rules_path, *sources.values(), *audits.values(), intake_path]: packet_bindings[str(p)] = sha(p)
    for selected_key, p in destinations.items(): packet_bindings[str(p)] = hashlib.sha256(blobs[selected_key]).hexdigest()
    return {'status': 'READY' if materialize else 'READY_FOR_CI_MATERIALIZATION',
            'native_proof_executions': 0, 'materialized': materialize,
            'selected_member_count': len(blobs), 'selected_member_bytes': sum(map(len, blobs.values())),
            'selected_unique_archive_member_count': len(physical),
            'selected_unique_archive_member_bytes': sum(map(len, physical.values())),
            'shared_original_context_bindings': overlaps,
            'plan_sha256': sha(PLAN_PATH), 'dependencies_manifest_sha256': sha(intake_path),
            'sources': {m: str(p) for m, p in sources.items()}, 'audits': {m: str(p) for m, p in audits.items()}, 'audit_sha256': audit_hashes,
            'dependencies': dependencies, 'targets': TARGETS, 'endpoint_count': 1,
            'packet_bindings': packet_bindings, 'checker_identity': identity,
            'checker_identity_receipt_sha256': sha(identity_path)}

if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--materialize', action='store_true')
    args = parser.parse_args()
    print(json.dumps(preflight(materialize=args.materialize), indent=2))
