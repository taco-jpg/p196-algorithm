"""Read original evidence only; never invoke Lean, a checker, GitHub, or a shell."""
from pathlib import Path, PurePosixPath
from datetime import datetime
from collections import Counter
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
ART = ROOT / 'artifact'
GATE = ART / 'gate'
TARGET = 'P196Research70.BMiddlePaddedValue'
ENDPOINTS = [TARGET + '.' + n for n in
             ['padded_digit_join', 'padded_value_join', 'actual_B_padded_middle_contract']]
EXPECTED_AXIOMS = {ENDPOINTS[0]: ['propext', 'Quot.sound'],
                   ENDPOINTS[1]: ['propext', 'Quot.sound'],
                   ENDPOINTS[2]: ['propext', 'Classical.choice', 'Quot.sound']}
SOURCE = '7aff81f7c92148b22a8b2dcfa69959b216821aeafdd8cafd45e74ccb7af74fd0'
OBJECT = '2320239de62650759d225ec81fa111647a4460b0d9e9a9a1a29d46fad4ddf43b'
HEAD = '452c93ba8d55d3c7f9a48349b5cf155e06e552ec'
checks = []

def require(condition, label):
    if not condition:
        raise AssertionError(label)
    checks.append(label)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def gitblob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def identity(path):
    raw = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'bytes': len(raw),
            'sha256': sha(raw), 'git_blob': gitblob(raw)}

def read(path):
    return json.loads(path.read_text())

def imports(source):
    return re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', source, re.M)

def axiom_log(path):
    raw = path.read_text()
    matches = list(re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", raw, re.S))
    require(len({m[1] for m in matches}) == len(matches), 'unique axiom names: ' + str(path.relative_to(ROOT)))
    require(re.sub(r"'([^']+)' depends on axioms: \[([^\]]*)\]", '', raw, flags=re.S).strip() == '',
            'axiom log contains only declaration results: ' + str(path.relative_to(ROOT)))
    return {m[1]: [a.strip() for a in m[2].split(',') if a.strip()] for m in matches}

archive_path = ROOT / 'artifact17802281231.zip'
archive_raw = archive_path.read_bytes()
require(len(archive_raw) == 2691356, 'original ZIP byte count')
require(sha(archive_raw) == 'ba174729466ae202e0bd22df5b27bbd190bad02691df62a877655f17f97d7bc2', 'original ZIP SHA256')
inventory = []
with zipfile.ZipFile(archive_path) as archive:
    members = [entry for entry in archive.infolist() if not entry.is_dir()]
    require(len(members) == 73, 'exactly 73 original artifact files')
    require(len({entry.filename for entry in members}) == 73, 'unique original ZIP paths')
    require({str(path.relative_to(ART)) for path in ART.rglob('*') if path.is_file()} ==
            {entry.filename for entry in members}, 'extracted files equal complete ZIP file set')
    for entry in sorted(members, key=lambda item: item.filename):
        name = PurePosixPath(entry.filename)
        require(not name.is_absolute() and '..' not in name.parts, 'relative artifact path: ' + entry.filename)
        data = archive.read(entry)
        require(data == (ART / entry.filename).read_bytes(), 'ZIP/extracted byte identity: ' + entry.filename)
        inventory.append({'path': entry.filename, 'bytes': len(data), 'sha256': sha(data),
                          'git_blob': gitblob(data), 'zip_compressed_bytes': entry.compress_size,
                          'zip_crc32': format(entry.CRC, '08x')})

r = read(GATE / 'receipt.json')
p = read(GATE / 'pins.json')
closure = read(GATE / 'frozen_packet/accepted-closure.json')
require(identity(GATE / 'receipt.json')['sha256'] ==
        'fa1f922023ba362dc5e2b160cc9f744a7507711afec31f2bcb15005378b3d770', 'original actual receipt SHA256')
require((GATE / 'receipt.json').stat().st_size == 156788, 'original actual receipt byte count')
require(r['workflow_run'] == '51669115539' and r['workflow_commit'] == HEAD and
        r['workflow_attempt'] == '1', 'actual workflow run/head/attempt')
require(r['status'] == 'R70_PADDED_GATE_PASSED' and r['phase'] == 'complete' and
        r['all_requested_module_gates_passed'] is True, 'actual complete gate status')
require(sha((GATE / 'pins.json').read_bytes()) == r['pins_sha256'] ==
        '4e455961e734f2b2e70ce3e222c9db7da65238d78a0ffce8fcca4a653229a5a9', 'released actual pins identity')
require(p['preparation_hold'] is r['preparation_hold'] is False, 'released scope')
for name, expected in p['prepared_files'].items():
    require(sha((GATE / 'frozen_packet' / name).read_bytes()) == expected, 'frozen prepared file: ' + name)
for name, expected in p['shared_helpers'].items():
    require(sha((GATE / 'frozen_packet/shared_helpers' / name).read_bytes()) == expected, 'frozen helper: ' + name)
require(r['runner_sha256'] == p['prepared_files']['padded_runner.py'] ==
        '9c50316678d1e33af65ff7eacb82095769e7defa148820a9f8014f101cb9094a', 'actual runner equals independently reviewed controller')
require(r['reviewed_runner_sha256'] == p['shared_helpers']['reviewed_runner.py'], 'inherited helper hash is separate from actual controller')
release = read(ART / 'release_check/receipt.json')
require(release['status'] == 'RELEASE_PREFLIGHT_ONLY_NO_NATIVE' and release['native_processes_started'] == 0
        and release['steps'] == [], 'release preflight started zero native processes')
require((ART / 'release_check/pins.json').read_bytes() == (GATE / 'pins.json').read_bytes(), 'release and native gate use identical pins')
for path in (ART / 'release_check/frozen_packet').rglob('*'):
    if path.is_file():
        require(path.read_bytes() == (GATE / 'frozen_packet' / path.relative_to(ART / 'release_check/frozen_packet')).read_bytes(),
                'release/native frozen byte identity: ' + str(path.relative_to(ART / 'release_check/frozen_packet')))

require(len(p['modules']) == len(r['modules']) == 1, 'exactly one new proof module')
target_pin, target_record = p['modules'][0], r['modules'][0]
require(target_pin['module'] == target_record['module'] == TARGET, 'new module name')
require(target_pin['audited_endpoints'] == ENDPOINTS, 'exact three target endpoint names')
source_path = GATE / 'frozen_packet' / target_pin['source_file']
source = source_path.read_bytes()
require(len(source) == target_pin['source_bytes'] == 3413 and
        sha(source) == target_pin['source_sha256'] == target_record['source_sha256'] == SOURCE,
        'actual source equals original statement-preserving 7aff bytes')
require(gitblob(source) == target_pin['git_blob'] == '07eb49287e6e4f33f32537e9c2b0228e6a4c0846', 'source Git blob')
require(imports(source.decode()) == target_pin['imports'] ==
        ['P196Research13.BMiddleActual', 'P196Research70.CanonicalIntervalValue'], 'exact target imports')
require(re.findall(r'^theorem ([A-Za-z0-9_]+)', source.decode(), re.M) ==
        [n.rsplit('.', 1)[1] for n in ENDPOINTS], 'exact three source theorem declarations')
audit_path = GATE / 'frozen_packet' / target_pin['audit_file']
require(audit_path.read_text() == 'import ' + TARGET + '\n' + ''.join('#print axioms ' + n + '\n' for n in ENDPOINTS),
        'imported audit imports exact object module and requests exactly three axiom reports')
object_path = GATE / 'candidate_objects' / (TARGET.replace('.', '/') + '.olean')
require(object_path.stat().st_size == 90920 and sha(object_path.read_bytes()) == OBJECT, 'actual emitted object bytes')
for key in ['object_sha256_before_replay', 'object_sha256_after_replay', 'object_sha256_after_audit']:
    require(target_record[key] == OBJECT, 'actual same emitted object: ' + key)
require(target_record['same_object'] is True and target_record['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
        and target_record['compile_mode'] == 'fresh_compile', 'actual three-stage target acceptance')
require(target_record['axioms'] == EXPECTED_AXIOMS, 'exact target axiom sets')

steps = r['steps']
require(len(steps) == r['native_processes_started'] == 3, 'exactly three native stages in completed run')
require([step['label'] for step in steps] == ['padded_00_' + TARGET + '_' + kind for kind in
        ['compile', 'replay', 'imported_audit']], 'native stage order and names')
require(len({step['pid'] for step in steps}) == 3, 'distinct reported native process identifiers')
object_root = steps[0]['cwd']
compiler = steps[0]['command'][0]
runtime_root = steps[0]['environment']['LEAN_SYSROOT']
require(steps[0]['command'] == [compiler, '-j1', '-DwarningAsError=true', '--root=' + object_root,
        '-o', object_root + '/' + TARGET.replace('.', '/') + '.olean',
        object_root + '/' + TARGET.replace('.', '/') + '.lean'], 'strict compile command')
require(compiler == runtime_root + '/bin/lean', 'compile executable belongs to bound runtime')
require(steps[1]['command'] == [str(PurePosixPath(runtime_root).parent / 'lean4checker'), TARGET]
        and steps[1]['cwd'] == object_root, 'official checker processes exactly the new module')
require(steps[2]['command'] == [compiler, '-j1', '-DwarningAsError=true', '--root=' + steps[2]['cwd'],
        steps[2]['cwd'] + '/P196Research70_BMiddlePaddedValueImportedAudit.lean'], 'strict imported axiom audit command')
for index, step in enumerate(steps):
    require(step['exit'] == 0 and step['status'] == 'PASSED' and step['wall_timeout'] is False,
            'actual successful native stage: ' + step['label'])
    require(step['limits'] == p['resource_limits'], 'exact native resource limits: ' + step['label'])
    require(step['environment'] == {'KERNEL_REPLAY_BATCH_SIZE': '1', 'KERNEL_REPLAY_JOBS': '1',
            'LEAN_NUM_THREADS': '1', 'LEAN_PATH': object_root, 'LEAN_SYSROOT': runtime_root},
            'single namespace and one-thread environment: ' + step['label'])
    log = GATE / 'logs' / (step['label'] + '.log')
    require(sha(log.read_bytes()) == step['log_sha256'], 'actual raw native log hash: ' + step['label'])
    require(datetime.fromisoformat(step['started_at_utc']) <= datetime.fromisoformat(step['finished_at_utc']),
            'native timestamp order: ' + step['label'])
    if index:
        require(datetime.fromisoformat(steps[index-1]['finished_at_utc']) <= datetime.fromisoformat(step['started_at_utc']),
                'native stages sequential: ' + step['label'])
require(axiom_log(GATE / 'logs' / (steps[0]['label'] + '.log')) == EXPECTED_AXIOMS,
        'actual compile axiom output matches all three original endpoints')
require(axiom_log(GATE / 'logs' / (steps[2]['label'] + '.log')) == EXPECTED_AXIOMS,
        'actual imported axiom output matches all three original endpoints')
require((GATE / 'logs' / (steps[1]['label'] + '.log')).read_bytes() == b'', 'actual checker success has empty diagnostic log')

zero_fields = ['accepted_research_dependency_compilations', 'accepted_research_dependency_replays',
               'dependency_proof_compilations', 'dependency_replays', 'original_dependency_compilations',
               'original_dependency_replays', 'legacy_imported_audit_compilations',
               'legacy_recovery_compilations', 'legacy_recovery_replays']
require(all(r[key] == 0 for key in zero_fields), 'zero accepted dependency compilation/replay or legacy recovery')
require(r['proof_module_compilations'] == r['mathematical_module_replays'] == r['imported_audit_compilations'] == 1,
        'one new compile, one new replay, one imported axiom audit')
require(r['ledger_created_or_modified'] is False and r['legacy_modules'] == [], 'no ledger mutation or legacy modules')
before, after = r['dependency_snapshot_before_native'], r['dependency_snapshot_after_native']
require(before == after and len(before) == 242, 'all 242 accepted dependency files unchanged through native stages')
require(r['accepted_dependencies'] == p['dependencies'] and len(p['dependencies']) == 78, 'exact original 78 dependency records')

metadata = {}
for label in ['accepted_A6', 'accepted_Gate5']:
    base = GATE / 'original_metadata' / label
    pin = p[label]
    files = [('manifest.json', 'manifest_sha256'), ('verification.json', 'report_sha256'),
             ('kernel-replay-ok.json', 'ledger_sha256'), ('native_replay_ledger_binding.json', 'binding_sha256')]
    for filename, key in files:
        require(sha((base / filename).read_bytes()) == pin[key], 'original metadata identity: ' + label + '/' + filename)
    manifest, report, ledger, binding = [read(base / filename) for filename, _ in files]
    require(manifest['source_commit'] == report['source_commit'] == pin['source_commit'] and
            str(manifest['run_id']) == str(pin['run_id']) and str(manifest['run_attempt']) == str(pin['run_attempt']),
            'original metadata run and source: ' + label)
    require(report['status'] == 'passed' and not report['errors'] and
            all(report['phases'][phase]['status'] == 'passed' for phase in ['rules', 'build', 'kernel_replay', 'axioms']),
            'original accepted gate phases: ' + label)
    require(binding['status'] == 'EXACT_OFFICIAL_LEDGER_COPY' and binding['entries_created_or_modified'] is False and
            binding['ledger_sha256'] == pin['ledger_sha256'] and binding['report_sha256'] == pin['report_sha256'],
            'unchanged original official ledger binding: ' + label)
    metadata[label] = {'manifest': manifest, 'report': report, 'ledger': ledger,
                       'rows': {row['module']: row for row in manifest['modules']}}
gate12_path = GATE / 'original_metadata/accepted_Gate12/direct196-e764-verification.json'
gate12 = read(gate12_path)
require(sha(gate12_path.read_bytes()) == p['accepted_Gate12']['report_sha256'] and
        gate12['source_commit'] == p['accepted_Gate12']['source_commit'], 'original Gate12 report and source identity')
require(gate12['status'] == 'passed' and not gate12['errors'] and
        all(gate12['phases'][phase]['status'] == 'passed' for phase in ['rules', 'build', 'kernel_replay', 'axioms']),
        'original Gate12 phases passed')
dependency_map = {row['module']: row for row in p['dependencies']}
expected_snapshot = {}
for name, row in dependency_map.items():
    manifest_row = metadata['accepted_Gate5']['rows'][name]
    require(manifest_row['imports'] == row['imports'] and manifest_row['computed_kernel_key'] == row['accepted_kernel_key'],
            'original carrier manifest imports and replay key: ' + name)
    require({f['path']: f for f in manifest_row['files']} == {f['path']: f for f in row['files']},
            'original carrier manifest source/object/trace records: ' + name)
    require(row['files'] == closure['nodes'][name]['files'] and row['imports'] == closure['nodes'][name]['imports'] and
            row['accepted_kernel_key'] == closure['nodes'][name]['accepted_kernel_key'], 'frozen closure dependency record: ' + name)
    source_hash = next(f['sha256'] for f in row['files'] if f['path'].endswith('.lean'))
    object_hash = next(f['sha256'] for f in row['files'] if f['path'].endswith('.olean'))
    if row['evidence'] == 'A6 original ledger':
        accepted = metadata['accepted_A6']
        require(accepted['ledger'].get(name) == row['accepted_kernel_key'] and
                accepted['rows'][name]['source_sha256'] == source_hash and
                accepted['rows'][name]['olean_sha256'] == object_hash and
                accepted['report']['source_modules_sha256'][name] == source_hash,
                'original A6 source/object/ledger acceptance: ' + name)
    else:
        require(row['evidence'] == 'Gate12 original accepted report; exact source/object key reused' and
                gate12['phases']['kernel_replay']['accepted_module_keys'][name] == row['accepted_kernel_key'] and
                gate12['source_modules_sha256'][name] == source_hash, 'original Gate12 source/key acceptance: ' + name)
    for entry in row['files']:
        expected_snapshot[entry['path'].removeprefix('lean/')] = entry['sha256']

component_details = []
origin_paths = {
    'accepted_R13_r13_647': ROOT.parent / 'r13_51662260380/artifact17798782439.zip',
    'accepted_R13_r13_final': ROOT.parent / 'r13_final51664353062/artifact17799348892.zip',
    'accepted_generic_r70_generic': ROOT.parent / 'generic51661571083/artifact17798323693.zip'}
component_specs = [(group, component) for group in ['accepted_R13', 'accepted_generic']
                   for component in p[group]['components']]
accepted_by_name = {row['module']: row for row in r['accepted_components']}
component_receipts = {}
for group, component in component_specs:
    name = component['module']
    label = group + '_' + component['origin']
    origin = p[group]['artifacts'][component['origin']]
    base = GATE / 'component_provenance' / label / component.get('evidence_prefix', '')
    receipt_path, pins_path = base / 'receipt.json', base / 'pins.json'
    old, old_pins = read(receipt_path), read(pins_path)
    expected_receipt_hash = component.get('evidence_receipt_sha256', origin['receipt_sha256'])
    expected_pins_hash = component.get('evidence_pins_sha256', origin['pins_sha256'])
    require(sha(receipt_path.read_bytes()) == expected_receipt_hash and sha(pins_path.read_bytes()) == expected_pins_hash
            and old['pins_sha256'] == expected_pins_hash, 'original component receipt and pins: ' + name)
    original_identity = component.get('original_identity', origin)
    require(str(old['workflow_run']) == str(original_identity['run_id']) and
            old['workflow_commit'] == original_identity['source_commit'] and old['workflow_attempt'] == '1',
            'original component run/head/attempt: ' + name)
    records = [entry for entry in old['modules'] if entry['module'] == name]
    require(len(records) == 1, 'unique original component module record: ' + name)
    record = records[0]
    require(record['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and record['same_object'] is True,
            'original component all three gates passed: ' + name)
    source_path_old = GATE / 'accepted_component_objects' / (name.replace('.', '/') + '.lean')
    object_path_old = GATE / 'accepted_component_objects' / (name.replace('.', '/') + '.olean')
    source_old, object_old = source_path_old.read_bytes(), object_path_old.read_bytes()
    require(len(source_old) == component['source_bytes'] and sha(source_old) == component['source_sha256'] == record['source_sha256']
            and gitblob(source_old) == component['source_git_blob'], 'original component source bytes and Git blob: ' + name)
    require(len(object_old) == component['object_bytes'] and sha(object_old) == component['object_sha256'],
            'original component object bytes: ' + name)
    require(all(record[key] == component['object_sha256'] for key in
                ['object_sha256_before_replay', 'object_sha256_after_replay', 'object_sha256_after_audit']),
            'original component same object through all three stages: ' + name)
    require(record['axioms'] == accepted_by_name[name]['axioms'], 'original component axiom identity: ' + name)
    expected_component = {**component, 'group': group, 'axioms': record['axioms']}
    require(accepted_by_name[name] == expected_component, 'actual component reuse record matches original evidence: ' + name)
    require(imports(source_old.decode()) == closure['nodes'][name]['imports'], 'actual component source import connectivity: ' + name)
    old_steps = []
    with zipfile.ZipFile(origin_paths[label]) as original_zip:
        original_zip_bytes = origin_paths[label].read_bytes()
        require(sha(original_zip_bytes) == origin['zip_sha256'] and len(original_zip_bytes) == origin['zip_bytes'],
                'complete locally preserved original ZIP: ' + label)
        prefix = component.get('evidence_prefix', '')
        require(original_zip.read(prefix + 'receipt.json') == receipt_path.read_bytes() and
                original_zip.read(prefix + 'pins.json') == pins_path.read_bytes(), 'original ZIP receipt/pins byte identity: ' + name)
        require(original_zip.read(component['source_file']) == source_old and
                original_zip.read(component['object_file']) == object_old, 'original ZIP source/object byte identity: ' + name)
        for kind in ['compile', 'replay', 'imported_audit']:
            label_old = component['steps'][kind]
            selected = [step for step in old['steps'] if step['label'] == label_old]
            require(len(selected) == 1 and selected[0]['exit'] == 0 and selected[0]['status'] == 'PASSED',
                    'original component native stage passed: ' + label_old)
            step = selected[0]
            log_path = base / (label_old + '.log')
            require(sha(log_path.read_bytes()) == step['log_sha256'] and
                    original_zip.read(prefix + 'logs/' + label_old + '.log') == log_path.read_bytes(),
                    'original component raw log byte identity: ' + label_old)
            if kind != 'replay':
                require(axiom_log(log_path) == record['axioms'], 'original component exact axiom log: ' + label_old)
            old_steps.append({'kind': kind, 'label': label_old, 'exit': step['exit'], 'log': identity(log_path)})
    for key in ['compiler_sha256', 'checker_sha256', 'checker_source_commit', 'checker_bundle_sha256']:
        require(old['runtime_reuse'][key] == r['runtime_reuse'][key] == p['runtime'][key],
                'same original runtime across component and consumer: ' + name + '/' + key)
    for ext, data in [('.lean', source_old), ('.olean', object_old)]:
        expected_snapshot[name.replace('.', '/') + ext] = sha(data)
    component_receipts[name] = old
    component_details.append({'module': name, 'original_run_id': int(old['workflow_run']),
                              'original_head': old['workflow_commit'], 'original_aggregate_status': old['status'],
                              'module_status': record['status'], 'source': identity(source_path_old),
                              'object': identity(object_path_old), 'receipt': identity(receipt_path),
                              'pins': identity(pins_path), 'axioms': record['axioms'],
                              'original_native_stages': old_steps, 'new_native_stages_for_this_dependency': 0})
require(len(component_details) == 4 and set(accepted_by_name) == {entry['module'] for _, entry in component_specs},
        'exactly four accepted research components reused')
require(expected_snapshot == before == after, 'all original 78 triples plus four source/object pairs bind exact 242 snapshots')
actual_old = component_receipts['P196Research13.BMiddleActual']
links = actual_old['accepted_research_objects']
require(len(links) == 2, 'accepted Actual uses exactly original FullWord and Projection objects')
for link in links:
    origin_record = component_receipts[link['module']]
    original_component = accepted_by_name[link['module']]
    require(link['current_native_stages'] == 0 and link['original_module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
            and link['original_aggregate_status'] == origin_record['status'] == 'FAILED'
            and link['original_run_id'] == int(origin_record['workflow_run'])
            and link['source_sha256'] == original_component['source_sha256']
            and link['object_sha256'] == original_component['object_sha256'],
            'accepted Actual imports independently passed original component: ' + link['module'])
generic_old = component_receipts['P196Research70.CanonicalIntervalValue']
require(len(generic_old['accepted_dependencies']) == 3 and
        all(row == dependency_map[row['module']] for row in generic_old['accepted_dependencies']),
        'generic three original dependencies are identical subset of accepted 78')

nodes = closure['nodes']
seen = set()
def visit(name):
    if name in seen:
        return
    require(name in nodes, 'closed import node: ' + name)
    seen.add(name)
    for dependency in nodes[name]['imports']:
        visit(dependency)
visit(TARGET)
require(seen == set(nodes) and len(seen) == 83, 'exact reachable 83-module closure')
require(not seen.intersection(closure['excluded_project_modules']), 'no ExactValue, clock, or legacy recovery dependency')
require(r['exact_transitive_dependency_count'] == 82 and r['original_accepted_objects_reused'] == 78 and
        r['accepted_research_objects_reused'] == 4 and r['scope'] == p['scope'], 'actual dependency and scope counters')

rt = GATE / 'runtime_provenance'
runtime_files, runtime_execution, runtime_manifest = [read(rt / name) for name in
                                                    ['runtime-files.json', 'execution.json', 'MANIFEST.json']]
for filename, key in [('runtime-files.json', 'runtime_files_sha256'), ('MANIFEST.json', 'manifest_sha256'),
                      ('lean4checker-source.bundle', 'checker_bundle_sha256')]:
    require(sha((rt / filename).read_bytes()) == p['runtime'][key], 'original runtime provenance identity: ' + filename)
for local, manifest_name in [('runtime-files.json', 'runtime-files.json'), ('execution.json', 'execution.json'),
                             ('lean4checker-source.bundle', 'source/lean4checker-source.bundle')]:
    data = (rt / local).read_bytes()
    require(runtime_manifest['files'][manifest_name] == {'bytes': len(data), 'sha256': sha(data)},
            'runtime original manifest byte binding: ' + local)
require(runtime_files['compiler_sha256'] == runtime_files['files']['bin/lean']['sha256'] ==
        runtime_execution['compiler_sha256'] == r['runtime_reuse']['compiler_sha256'] == p['runtime']['compiler_sha256'],
        'original runtime compiler identity across file inventory/execution/pins/actual run')
require(runtime_manifest['files']['runtime/lean4checker']['sha256'] == runtime_execution['checker_sha256'] ==
        r['runtime_reuse']['checker_sha256'] == p['runtime']['checker_sha256'], 'official checker binary identity across original metadata and actual run')
require(runtime_execution['checker_commit'] == r['runtime_reuse']['checker_source_commit'] == p['runtime']['checker_source_commit'],
        'official checker source commit')
require(str(runtime_execution['run']) == str(p['runtime']['run_id']) and runtime_execution['attempt'] == '1'
        and runtime_execution['workflow_source'] == p['runtime']['source_commit'], 'original runtime run/attempt/workflow source')
require(runtime_execution['status'] == runtime_manifest['status'] == 'OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED'
        and runtime_execution['complete_official_distribution'] is True and
        len(runtime_files['files']) == r['runtime_reuse']['runtime_file_count'] == 4617,
        'original official runtime export status and file inventory')
require(r['runtime_reuse']['checker_rebuilt'] is r['runtime_reuse']['runtime_rebuilt'] is False, 'accepted runtime reused without rebuild')

require(r['dedup']['current_run'] == 51669115539 and r['dedup']['empty_run_jobs'] == {'jobs': [], 'total_count': 0}
        and r['dedup']['empty_run_artifacts'] == {'artifacts': [], 'total_count': 0}, 'exact earlier zero-job run dedup evidence retained')
history = r['dedup']['reviewed_previous_runs']
require(len(history) == 3 and history[0] == p['reviewed_prior_workflow_runs'][0] and
        history[1] == p['reviewed_empty_clock_run'] and history[2] == p['reviewed_clock_run'], 'actual dedup uses all three frozen reviewed histories')
require(r['canonical_whole_project_pass'] is r['p196_proved_or_disproved'] is False and
        r['claims'] == p['claims'] == {'canonical_middle': False, 'p196_proved_or_disproved': False, 'upstream_r13_assumed': False},
        'scope preserves padded meaning and makes no global P196 or canonical-middle claim')

inventory_doc = {'schema': 'p196-r70-actual-padded-artifact-inventory-v1',
                 'workflow_run': 51669115539, 'workflow_head': HEAD,
                 'artifact_id': 17802281231, 'archive': identity(archive_path),
                 'original_file_count': len(inventory), 'total_original_file_bytes': sum(row['bytes'] for row in inventory),
                 'all_extracted_files_byte_identical_to_original_zip': True, 'files': inventory}
inventory_path = ROOT / 'independent_artifact_inventory_73.json'
inventory_path.write_text(json.dumps(inventory_doc, indent=2, sort_keys=True) + '\n')
statement_headers = re.findall(r'^theorem .*? := by', source.decode(), re.M | re.S)
require(len(statement_headers) == 3, 'three complete exact theorem headers retained in audit')
review = {
    'schema': 'p196-r70-independent-actual-padded-audit-v1',
    'reviewer': '/root/formalization_backlog',
    'status': 'ACTUAL_THREE_STAGE_PADDED_ACCEPTANCE_INDEPENDENTLY_AUDITED',
    'workflow_run': 51669115539, 'workflow_head': HEAD, 'workflow_attempt': 1,
    'job_id_supplied_by_parent_observation': 159716780822,
    'job_id_locally_rechecked_against_jobs_api': False,
    'artifact_id': 17802281231, 'archive': identity(archive_path),
    'actual_receipt': identity(GATE / 'receipt.json'), 'actual_pins': identity(GATE / 'pins.json'),
    'inventory': identity(inventory_path), 'original_artifact_files': 73,
    'target': {'module': TARGET, 'source': identity(source_path), 'object': identity(object_path),
               'audit_source': identity(audit_path), 'exact_endpoints': ENDPOINTS,
               'exact_statement_headers': statement_headers, 'axioms': EXPECTED_AXIOMS,
               'same_object_through_compile_replay_and_imported_audit': True,
               'imported_audit_kind': 'Exact imported #print axioms declarations; no separate expected-type examples'},
    'actual_native_stages': [{**step, 'raw_log': identity(GATE / 'logs' / (step['label'] + '.log'))} for step in steps],
    'accepted_components': component_details,
    'dependencies': {'reachable_project_modules_including_target': 83, 'accepted_dependencies': 82,
                     'original_core_modules': 78, 'accepted_research_components': 4,
                     'unchanged_snapshot_file_count': 242, 'snapshot_before_equals_after': True,
                     'snapshot_canonical_json_sha256': sha(json.dumps(before, sort_keys=True, separators=(',', ':')).encode()),
                     'original_acceptance_categories': dict(Counter(row['evidence'] for row in p['dependencies'])),
                     'original_dependency_compilations': 0, 'original_dependency_replays': 0,
                     'accepted_research_dependency_compilations': 0, 'accepted_research_dependency_replays': 0,
                     'legacy_recovery_compilations': 0, 'legacy_recovery_replays': 0,
                     'all_original_component_native_logs_match_their_complete_prior_zip_bytes': True},
    'runtime': {'actual_runtime_reuse': r['runtime_reuse'],
                'original_provenance_files': [identity(rt / name) for name in
                    ['runtime-files.json', 'execution.json', 'MANIFEST.json', 'lean4checker-source.bundle']],
                'original_runtime_run': p['runtime']['run_id'], 'runtime_workflow_source': p['runtime']['source_commit'],
                'toolchain': p['toolchain'], 'limits': p['resource_limits']},
    'review_method': {'native_proof_processes_started': 0, 'network_or_api_queries': 0,
                     'artifact_or_source_mutations': 0, 'metadata_assertions_passed': len(checks),
                     'checks': checks},
    'verification_limits': [
        'This audit reads the completed native run evidence and hashes original bytes; it does not execute Lean or lean4checker again.',
        'The current artifact contains the new object and four accepted component source/object pairs. The 78 core source/object/trace triples are independently matched through the original manifests, acceptance ledgers/reports, frozen pins, and equal actual before/after snapshots; those 234 original raw files are not bundled in this output ZIP.',
        'The compiler and checker binaries are not duplicated in this output ZIP. Their actual-run identities are bound to the exact original runtime manifest, execution record, 4,617-file inventory, and source bundle; the binaries are not locally rehashed by this review.',
        'Job id 159716780822 is attributed to the parent observation. The original proof receipt directly binds run 51669115539, head 452c93ba8d55d3c7f9a48349b5cf155e06e552ec, and attempt 1.',
        'The fixed-width middle may have leading zeroes. The accepted value equation does not assert canonical middle digits or an ordinary reverse-and-add step for the unpadded middle.',
        'The frozen preparation closure/source comments retain their historical pending status. Actual acceptance is established by the original completed gate receipt and three native-stage logs.',
        'This evidence establishes the three named local lemmas only; it does not establish a whole-project build or prove/disprove P196.'
    ],
    'findings': {'actual_native_failure': None, 'source_or_object_mismatch': None,
                 'component_provenance_gap': None, 'new_target_axiom_gap': None,
                 'p196_proved_or_disproved': False, 'canonical_middle_claim': False}
}
review_path = ROOT / 'independent_actual_audit.json'
review_path.write_text(json.dumps(review, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': review['status'], 'checks': len(checks),
                  'review': identity(review_path), 'inventory': identity(inventory_path),
                  'script': identity(Path(__file__)), 'target_object': identity(object_path),
                  'native_processes_started_by_review': 0}, indent=2))
