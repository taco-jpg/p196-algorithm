#!/usr/bin/env python3
"""Build a small exact delta over the unchanged hosted 116-pair payload."""
from pathlib import Path
import copy, hashlib, importlib.util, json, re, shutil, sys, zipfile

ROOT = Path('/workspace/scratch/d13daec297ef')
HERE = ROOT / 'spatial_left/remote_periodfree_ci'
PACKAGE = Path('/tmp/p196_d13_periodfree_ci/package')
CI_REL = Path('research/ci/d13_spatial4_periodfree')
CI = PACKAGE / CI_REL
OLD = ROOT / 'spatial_left/remote_left_main_ci'
BASE_PINS = OLD / 'package/research/ci/d13_spatial4_left_main/source_pins.json'
BASE_ZIP = OLD / 'package/research/ci/d13_spatial4_left_main/payload.zip'
WIDTH = ROOT / 'spatial_left/rigidity_period_free/left01/width_cache/MANIFEST.json'
CONE = ROOT / 'spatial_left/rigidity_period_free/cone01/VERIFIED.json'
FIELDS_INTAKE = OLD / 'INTAKE.json'
BRANCH = 'research/d13-spatial4-left-main-ci'
PARENT = '5a021f59c75ac0d0aaf1ad2472f2fbe0b85f3da5'
TARGET_DIRS = ['left01', 'physical01', 'main01', 'returns01']
spec = importlib.util.spec_from_file_location('periodfree_gate', HERE / 'gate.py')
gate = importlib.util.module_from_spec(spec); spec.loader.exec_module(gate)
sha = gate.sha
atomic = gate.atomic

def load_exact(path, expected=None):
    path = Path(path)
    if expected is not None: assert sha(path) == expected, path
    return json.loads(path.read_text())

def contains(tree, record):
    if tree == record: return True
    if isinstance(tree, dict): return any(contains(value, record) for value in tree.values())
    if isinstance(tree, list): return any(contains(value, record) for value in tree)
    return False

def selected_success(record, phase):
    if phase == 'compile':
        return record.get('exit_code', record.get('exit')) == 0
    if phase == 'official_kernel_replay' and ('exit_code' in record or 'exit' in record):
        return record.get('exit_code', record.get('exit')) == 0
    steps = record.get('steps', [])
    replay = [step for step in steps if step.get('step') == 'kernel_replay']
    if not replay or not all(step.get('exit') == 0 for step in steps): return False
    if phase == 'compile_and_official_kernel_replay': return record.get('compile_exit') == 0
    return phase == 'official_kernel_replay'

def main():
    CI.mkdir(parents=True, exist_ok=True)
    base = load_exact(BASE_PINS, gate.BASE_PINS_SHA)
    assert sha(BASE_ZIP) == gate.BASE_ZIP_SHA
    assert len(base['modules']) == 116
    files = copy.deepcopy(base['files']); modules = copy.deepcopy(base['modules'])
    evidence = copy.deepcopy(base['evidence']); added_files = {}; origins = {}
    provenance = {}

    def add_file(path, member, expected=None):
        path = Path(path); digest = sha(path)
        if expected is not None: assert digest == expected, (path, expected, digest)
        binding = {'sha256': digest, 'bytes': path.stat().st_size}
        if member in files:
            assert files[member] == binding, ('Incompatible duplicate', member)
            return member
        files[member] = binding; added_files[member] = binding
        origins[member] = {'path': str(path), **binding}
        return member

    def add_evidence(path, expected=None, label=None):
        path = Path(path); digest = sha(path)
        name = label or path.name
        member = 'evidence/periodfree/' + digest + '_' + name
        add_file(path, member, expected)
        if not any(record['member'] == member for record in evidence):
            evidence.append({'member': member, 'sha256': digest})
        return member

    def add_pair(name, source, obj, source_hash, object_hash, extra):
        assert name not in modules, ('Duplicate module', name)
        rel = Path(*name.split('.'))
        source_member = 'sources/' + rel.with_suffix('.lean').as_posix()
        object_member = 'lib/' + rel.with_suffix('.olean').as_posix()
        add_file(source, source_member, source_hash); add_file(obj, object_member, object_hash)
        modules[name] = {'source': source_member, 'source_sha256': source_hash,
            'object': object_member, 'object_sha256': object_hash,
            'imports': gate.imports(Path(source).read_bytes()),
            'status': 'EXISTING_VERIFIED_EXACT_PAIR_REUSED', 'new_compilation': False, **extra}

    width = load_exact(WIDTH, '9ca0c9db755bf5528082672fb08eb899eecc3bfe26acda0ef827605ce92389ca')
    assert width['status'] == 'SOURCE_OBJECT_RECEIPT_REUSE_PASS' and len(width['modules']) == 10
    wm = add_evidence(WIDTH); width_checks = {}
    add_evidence(width['intake'], width['intake_sha256'])
    for item in width['extra_evidence']: add_evidence(item['path'], item['sha256'])
    for name, binding in width['modules'].items():
        checks = []
        for item in binding['source_compile_and_replay_evidence']:
            receipt = item['retained_receipt']; raw = load_exact(receipt['path'], receipt['sha256'])
            selected = item['selected_record']
            assert selected_success(selected, item['phase'])
            assert selected['source_sha256'] == binding['source']['sha256']
            assert contains(raw, selected), ('Selected original record missing', name, item['phase'])
            checks.append({'phase': item['phase'], 'member': add_evidence(receipt['path'], receipt['sha256']),
                           'selected_record': selected})
        assert {item['phase'] for item in checks} in [
            {'compile', 'official_kernel_replay'}, {'compile_and_official_kernel_replay'}]
        add_pair(name, binding['source']['path'], binding['object']['path'],
                 binding['source']['sha256'], binding['object']['sha256'], {'provenance_manifest': wm})
        width_checks[name] = checks
    provenance['width'] = {'manifest': wm, 'selected_receipts': width_checks,
        'scope': width['scope'], 'no_new_compilation_or_replay': True}

    cone = load_exact(CONE, '95e0105cbc2dbf07f40f9a74a92c4ef2a6c7596d3427ce5815def38b74c59de4')
    assert cone['status'] == 'STRICT_BUILD_OFFICIAL_REPLAY_AXIOM_AUDIT_PASS'
    cr = load_exact(cone['receipt'], cone['receipt_sha256'])
    assert len(cr) == 2 and {item['action'] for item in cr} == {'build', 'replay'}
    assert all(item['exit_code'] == 0 and item['source_sha256'] == cone['source_sha256']
               and item['olean_sha256'] == cone['object_sha256'] for item in cr)
    cd = load_exact(cone['dependency_manifest'], cone['dependency_manifest_sha256'])
    for name, binding in cd['modules'].items():
        assert modules[name]['source_sha256'] == binding['source']['sha256']
        assert modules[name]['object_sha256'] == binding['object']['sha256']
    cm = add_evidence(CONE); crm = add_evidence(cone['receipt'], cone['receipt_sha256'])
    cdm = add_evidence(cone['dependency_manifest'], cone['dependency_manifest_sha256'])
    for path in Path(cone['receipt']).parent.iterdir():
        if path.is_file() and path.suffix in ('.json', '.log'): add_evidence(path)
    add_pair(cone['module'], cone['source'], cone['object'], cone['source_sha256'], cone['object_sha256'],
             {'verified_record': cm, 'paired_receipt': crm, 'dependency_manifest': cdm})
    provenance['cone'] = {'verified_record': cm, 'paired_receipt': crm, 'dependency_manifest': cdm}

    intake = load_exact(FIELDS_INTAKE, 'd0a6334f3fb2283e010f1f6cf37f3948a6793ea5d88c2868c3770766cf341ed3')
    assert intake['status'] == 'ACTUAL_HOSTED_ARTIFACT_INTAKE_PASS'
    assert intake['source_commit'] == '69a594d58f2040fc67aa784a6788e522ff38eb6f'
    assert intake['receipt_commit'] == PARENT and intake['manifest_sha256'] == gate.BASE_PINS_SHA
    fields = load_exact(OLD / 'permanent/target-1.json', '34c38f59df027f28d96e9a4527edf3a5884967aba29701abba089a5d9b6f5b63')
    full = load_exact(OLD / 'permanent/strict-object-verification.json', intake['remote_receipt_sha256'])
    assert full['targets'][gate.FIELDS_MODULE] == fields and full['status'] == 'passed'
    assert fields['status'] == 'passed' and fields['strict_object_and_replayed_object_identical']
    assert fields['source_sha256'] == gate.FIELDS_SOURCE_SHA and fields['object_sha256'] == gate.FIELDS_OBJECT_SHA
    assert all(not value for value in fields['axioms'].values())
    fm = add_evidence(OLD / 'permanent/target-1.json')
    fr = add_evidence(OLD / 'permanent/strict-object-verification.json', intake['remote_receipt_sha256'])
    fi = add_evidence(FIELDS_INTAKE); field_logs = {}
    for phase in ('build', 'replay', 'endpoint_audit'):
        action = fields[phase]; assert action['status'] == 'passed' and action['exit_code'] == 0
        path = Path(intake['extracted_root']) / Path(action['log']).name
        field_logs[phase] = add_evidence(path, action['log_sha256'])
    add_evidence(Path(intake['extracted_root']) / 'AuditTarget1.lean')
    fb = intake['target_bindings'][gate.FIELDS_MODULE]
    add_pair(gate.FIELDS_MODULE, fb['durable_source'], fb['durable_object'], gate.FIELDS_SOURCE_SHA,
             gate.FIELDS_OBJECT_SHA, {'verified_record': fm, 'paired_receipt': fr, 'intake': fi})
    provenance['fields'] = {'target_record': fm, 'full_receipt': fr, 'intake': fi, 'logs': field_logs}

    targets = {}
    for folder, (name, digest) in zip(TARGET_DIRS, gate.TARGET_SOURCE_PINS.items()):
        rel = Path(*name.split('.'))
        source = ROOT / 'spatial_left/rigidity_period_free' / folder / 'lean' / rel.with_suffix('.lean')
        source_member = 'sources/' + rel.with_suffix('.lean').as_posix()
        add_file(source, source_member, digest)
        public_path = Path('research/checkpoints/d13-periodfree') / rel.with_suffix('.lean')
        target_path = PACKAGE / public_path; target_path.parent.mkdir(parents=True, exist_ok=True)
        target_path.write_bytes(source.read_bytes())
        endpoints = [name.removeprefix('P196.') + '.' + endpoint for endpoint in gate.TARGET_ENDPOINTS[name]]
        targets[name] = {'source': source_member, 'source_sha256': digest,
            'object': 'lib/' + rel.with_suffix('.olean').as_posix(), 'imports': gate.imports(source.read_bytes()),
            'endpoints': endpoints, 'new_compilation': True, 'public_source_path': public_path.as_posix()}
    for relative in [
        'rigidity_period_free/left01/PREPARED.json',
        'rigidity_period_free/left01/PUBLICATION_RECEIPT.json',
        'rigidity_period_free/physical01/INDEPENDENT_REVIEW.json',
        'rigidity_period_free/main01/INDEPENDENT_REVIEW.json',
        'rigidity_period_free/returns01/ROOT_INDEPENDENT_REVIEW.json',
    ]: add_evidence(ROOT / 'spatial_left' / relative)

    delta = CI / 'delta.zip'; temp = delta.with_suffix('.zip.tmp')
    with zipfile.ZipFile(temp, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for member in sorted(added_files):
            source = Path(origins[member]['path']); assert sha(source) == added_files[member]['sha256']
            info = zipfile.ZipInfo(member, (1980, 1, 1, 0, 0, 0))
            info.create_system = 3; info.external_attr = (0o100444 << 16)
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, source.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    temp.replace(delta)
    shutil.copyfile(HERE / 'gate.py', CI / 'gate.py')
    shutil.copyfile(__file__, CI / 'prepare_delta.py')
    c = {'schema': 2, 'status': 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT',
        'branch': BRANCH, 'parent_commit': PARENT, 'target_order': list(gate.TARGET_SOURCE_PINS),
        'targets': targets, 'modules': modules, 'verified_dependency_count': len(modules),
        'files': files, 'evidence': evidence, 'added_provenance': provenance,
        'base': {'pins_path': 'research/ci/d13_spatial4_left_main/source_pins.json',
            'pins_sha256': gate.BASE_PINS_SHA, 'source_commit': intake['source_commit'],
            'receipt_commit': PARENT, 'sha256': gate.BASE_ZIP_SHA, 'bytes': BASE_ZIP.stat().st_size,
            'parts': base['payload_parts'], 'files': base['files']},
        'delta': {'path': (CI_REL / 'delta.zip').as_posix(), 'sha256': sha(delta),
                  'bytes': delta.stat().st_size, 'files': added_files},
        'expected_compiler_sha256': gate.COMPILER_SHA, 'expected_checker_sha256': gate.CHECKER_SHA,
        'checker_source_commit': gate.CHECKER_COMMIT, 'dependency_compilation_permitted': False,
        'dependency_replay_repeated': False, 'main_mutation_permitted': False,
        'controller_sha256': sha(HERE / 'gate.py'), 'generator_sha256': sha(__file__),
        'scope': 'New direct-time finite/infinite spatial-four LEFT-chain exclusion and positive multiple-of-76 return adapter. Four sources remain pending their own gates. No P196 verdict, RIGHT assumption, or new finite enumeration.'}
    with zipfile.ZipFile(BASE_ZIP) as oldzip, zipfile.ZipFile(delta) as newzip:
        def read(member):
            return newzip.read(member) if member in added_files else oldzip.read(member)
        for member, binding in files.items():
            data = read(member)
            assert len(data) == binding['bytes'] and hashlib.sha256(data).hexdigest() == binding['sha256']
        gate.validate_plan(c, read)
    atomic(CI / 'source_pins.json', c)
    atomic(HERE / 'PAYLOAD_ORIGINS.json', {'base_zip': str(BASE_ZIP), 'base_zip_sha256': gate.BASE_ZIP_SHA,
        'delta': str(delta), 'delta_sha256': sha(delta), 'new_members': origins})
    atomic(HERE / 'PREPARED.json', {'status': 'PREPARED_PENDING_INDEPENDENT_GATE_REVIEW_NO_DISPATCH',
        'package': str(PACKAGE), 'branch': BRANCH, 'parent_commit': PARENT,
        'controller': str(CI / 'gate.py'), 'controller_sha256': sha(CI / 'gate.py'),
        'manifest': str(CI / 'source_pins.json'), 'manifest_sha256': sha(CI / 'source_pins.json'),
        'delta': str(delta), 'delta_sha256': sha(delta), 'delta_bytes': delta.stat().st_size,
        'unchanged_base_zip_sha256': gate.BASE_ZIP_SHA, 'base_reuploaded': False,
        'verified_dependencies': len(modules), 'input_files': len(files), 'delta_files': len(added_files),
        'target_order': c['target_order'], 'target_source_hashes': gate.TARGET_SOURCE_PINS,
        'fields_actual_intake_sha256': sha(FIELDS_INTAKE), 'compiler_invoked': False,
        'checker_invoked': False, 'all_bytes_rehashed_without_extraction': True,
        'complete_initial_closure_and_new_target_order_checked': True})
    print(json.dumps(json.loads((HERE / 'PREPARED.json').read_text()), indent=2))

if __name__ == '__main__': main()
