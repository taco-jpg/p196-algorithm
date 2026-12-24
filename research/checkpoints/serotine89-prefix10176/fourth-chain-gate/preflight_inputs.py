#!/usr/bin/env python3
"""Exact four-import intake for two new modules. No compiler/checker execution. Default CLI is read-only."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, shutil, tarfile, tempfile, types, zipfile

PACKET = Path(__file__).resolve().parent
REPO = PACKET.parents[3]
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
assert INITIAL_PLAN['expected_module_count'] == 2
assert INITIAL_PLAN['expected_endpoint_count'] == 4
assert INITIAL_PLAN['status'] in {'PENDING_FINAL_SOURCE_FREEZE', 'FROZEN_SOURCE_ONLY'}
TARGETS = [item['module'] for item in INITIAL_PLAN['modules']]
assert TARGETS == ['P196.Prefix10176.FourthChain7114', 'P196.Prefix10176.GrowingPredecessorFourth']
assert all(len(item['endpoints']) == len(set(item['endpoints'])) == 2 for item in INITIAL_PLAN['modules'])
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
    assert plan['expected_module_count'] == 2 and plan['expected_endpoint_count'] == 4
    for item in plan['modules']:
        target = item['module']; names = item['endpoints']
        source = bound(REPO, item['source']); audit = bound(REPO, item['audit'])
        assert source.stat().st_size == item['source']['bytes']
        assert audit.stat().st_size == item['audit']['bytes']
        assert item['direct_imports'] == ([FURTHER] if target == TARGETS[0] else [TRANSPORT])
        source_clean = validate_lean(rules, source, item['direct_imports'])
        audit_clean = validate_lean(rules, audit, [target])
        source_prints = re.findall(r'^[ \t]*#print axioms\s+(\S+)', source_clean, re.M)
        assert [n if n.startswith(target + '.') else target + '.' + n for n in source_prints] == names
        assert re.findall(r'^[ \t]*#print axioms\s+(\S+)', audit_clean, re.M) == names
        checks = re.findall(r'^[ \t]*#check\s+@?(\S+)', audit_clean, re.M)
        assert checks == [] or checks == names
        assert len(re.findall(r'^[ \t]*example\b', audit_clean, re.M)) == 2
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
            'plan_sha256': sha(PLAN_PATH), 'dependencies_manifest_sha256': sha(intake_path),
            'sources': {m: str(p) for m, p in sources.items()}, 'audits': {m: str(p) for m, p in audits.items()}, 'audit_sha256': audit_hashes,
            'dependencies': dependencies, 'targets': TARGETS, 'endpoint_count': 4,
            'packet_bindings': packet_bindings, 'checker_identity': identity,
            'checker_identity_receipt_sha256': sha(identity_path)}

if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--materialize', action='store_true')
    args = parser.parse_args()
    print(json.dumps(preflight(materialize=args.materialize), indent=2))
