#!/usr/bin/env python3
"""Prepare exact repair bindings and regular-file copies; never run native tools."""
import ast, copy, difflib, hashlib, json, re
from pathlib import Path

ROOT = Path('/workspace/scratch/ee28969dc423')
OLD = ROOT / 'evidence/continuation_v2_gate'
OUT = ROOT / 'evidence/continuation_v2_repair_gate'
REVISION = ROOT / 'completewidth/revisions/v2_compile_repair001'
MODULE = 'P196.NeutralNineCap.EightBulkCompleteWidthContinuationV2'
OLD_CONTROLLER_SHA = '223af09fd108f40a46988b01cbfdcf03e960acb3cea0394902de27f8a2b353c6'
OLD_SOURCE_SHA = '202ad93bdb2e74f248621579ed4517c3f281d183876e84c8832f2da20ce66fa4'
NEW_SOURCE_SHA = 'da454bd193ae43ec15a45625a7d56630421dac6c7296199bfe511b1075878e84'
OLD_ASSEMBLY_SHA = 'c56db78c0c2db8b7f4207d0dba85e71aa1cfd302893308111d27ed73c1c91032'
OLD_INPUT_SHA = 'b3cb57232c2e962ad75ae66b3b41922759e2df76b2cbb55197c7cc91118f0a7d'
OLD_ENDPOINTS_SHA = 'b5233ac37a6e791b0b927e9a73ded9daf18e353adbd48898a0aba63fe6a28dc4'
PATCH_SHA = '5cdf49afe887b3011a43afd2eb4ed01f27f899473970de56ea70f1e7d20057b6'
ROOT_REVIEW_SHA = 'b5cf49f2bae567a97089c7886f0402c31845318dd168813f0ab46fd29232a583'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def checked(path, expected):
    path = Path(path)
    assert path.is_file() and not path.is_symlink(), str(path)
    data = path.read_bytes()
    assert digest(data) == expected, str(path)
    return data

def write(path, data):
    path = Path(path)
    assert path.is_relative_to(OUT) and not path.is_symlink()
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.is_file() and path.read_bytes() == data, str(path)
    else:
        with path.open('xb') as handle:
            handle.write(data)
    return {'path': str(path), 'sha256': digest(data), 'bytes': len(data)}

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()

original_gate = checked(OLD / 'gate.py', OLD_CONTROLLER_SHA).decode()
original_input = json.loads(checked(OLD / 'input_manifest.json', OLD_INPUT_SHA))
original_assembly = json.loads(checked(OLD / 'assembly.json', OLD_ASSEMBLY_SHA))
original_endpoints = json.loads(checked(OLD / 'endpoints.json', OLD_ENDPOINTS_SHA))
original_source = checked(original_assembly['source'], OLD_SOURCE_SHA)
repaired_path = REVISION / Path(*MODULE.split('.')).with_suffix('.lean')
repaired = checked(repaired_path, NEW_SOURCE_SHA)
patch = checked(REVISION / 'source_repair.patch', PATCH_SHA)
expected_patch = ''.join(difflib.unified_diff(
    original_source.decode().splitlines(keepends=True), repaired.decode().splitlines(keepends=True),
    fromfile='failed202ad/EightBulkCompleteWidthContinuationV2.lean.txt',
    tofile='repair001/EightBulkCompleteWidthContinuationV2.lean.txt')).encode()
assert patch == expected_patch and len(re.findall(rb'^@@ ', patch, re.M)) == 4
headers = re.findall(rb'^theorem\b.*?:=\s*by\b', original_source, re.M | re.S)
assert len(headers) == 31 and headers == re.findall(rb'^theorem\b.*?:=\s*by\b', repaired, re.M | re.S)
history = copy.deepcopy(original_assembly['preserved_history'])

def preserve(path, expected, name):
    data = checked(path, expected)
    snapshot = OUT / 'history' / name
    write(snapshot, data)
    history.append({'original': str(path), 'snapshot': str(snapshot), 'sha256': expected})
    return {'path': str(path), 'snapshot': str(snapshot), 'sha256': expected, 'bytes': len(data)}

old_controller = preserve(OLD / 'gate.py', OLD_CONTROLLER_SHA, '223af09fd108-gate.py')
old_assembly = preserve(OLD / 'assembly.json', OLD_ASSEMBLY_SHA, 'c56db78c0c2d-assembly.json')
old_source = preserve(Path(original_assembly['source']), OLD_SOURCE_SHA, '202ad93bdb2e-failed-source.lean.txt')
old_input = preserve(OLD / 'input_manifest.json', OLD_INPUT_SHA, 'b3cb57232c2e-input_manifest.json')
old_endpoints = preserve(OLD / 'endpoints.json', OLD_ENDPOINTS_SHA, 'b5233ac37a6e-endpoints.json')
preserve(OLD / 'delta_review.json', '3a683f6ba6e86c8b089072f8b32f75aac78a2a3217474da291bffe7a4368c40a',
         '3a683f6ba6e8-original_delta_review.json')
patch_ref = preserve(REVISION / 'source_repair.patch', PATCH_SHA, '5cdf49afe887-source_repair.patch')
repair_ref = preserve(REVISION / 'source_repair.json', '6312b1701ec40d2a299c75c28e44429352930083fa2dd8fedfa35c240c41e6b0',
                      '6312b1701ec4-source_repair.json')
review_ref = preserve(ROOT / 'completewidth/revisions/root_source_repair_review.json', ROOT_REVIEW_SHA,
                      'b5cf49f2bae5-root_source_repair_review.json')
failed_base = ROOT / 'evidence/hosted_v2_run_51660725300/snapshot/gate/attempts/compile/attempt001'
failure_ref = preserve(failed_base / 'final.json', 'cf0eaa25202762a1fdb458fe997e0af9704b6f63b5589358974c3db3fc9af49e',
                       'cf0eaa252027-failed_compile_receipt.json')
log_ref = preserve(failed_base / 'native.log', '58e43085f585c99a45924c0baf01b6bffdde0214e03ebbba37eba8b994212948',
                   '58e43085f585-failed_compile_native.log')
assembly = {
    'schema': 'p196-completewidth-v2-four-hunk-repair-assembly-v1',
    'status': 'SOURCE_REPAIR_ONLY_PENDING_NATIVE', 'module': MODULE,
    'source': str(repaired_path), 'source_sha256': NEW_SOURCE_SHA, 'source_bytes': len(repaired),
    'endpoints': original_assembly['endpoints'], 'external_import_union': original_assembly['external_import_union'],
    'preserved_history': history,
    'failed_controller': old_controller, 'failed_assembly': old_assembly, 'failed_source': old_source,
    'failed_input_manifest': old_input, 'failed_endpoint_manifest': old_endpoints,
    'actual_failed_compile': {'run': 51660725300, 'receipt': failure_ref, 'log': log_ref,
                             'preservation_commit': 'a6112c9bff52c92a1cad7277a791cf99570b9200'},
    'repair_patch': patch_ref, 'source_repair_record': repair_ref, 'source_review': review_ref,
    'four_hunks': 4, 'statement_headers_count': 31, 'statement_headers_sha256': digest(b'\n\x00'.join(headers)),
    'repaired_bodies_equal_failed_v2': False, 'repaired_bodies_equal_v1': False,
    'original_namespace_endpoint_groups': [5, 5, 3, 4, 14], 'assembly_proof_credit': 0, 'native_processes_launched': 0,
    'source_checkpoint': {'repository': 'taco-jpg/p196-algorithm', 'commit': 'fbb30ad534996bde6f61ea686c578a7f4384e9be',
                          'path': 'research/checkpoints/serotine24-same-tail-20261224/hosted-v2-31/repair001/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean.txt'}
}
assembly_file = write(OUT / 'assembly.json', json_bytes(assembly))
endpoints = {'module': MODULE, 'source_sha256': NEW_SOURCE_SHA,
             'assembly_sha256': assembly_file['sha256'], 'endpoints': original_endpoints['endpoints']}
endpoints_file = write(OUT / 'endpoints.json', json_bytes(endpoints))
manifest = copy.deepcopy(original_input)
manifest.update(schema='p196-one-module-continuation-v2-repair-inputs-v1',
                overlay=str(OUT / 'overlay'), preserved_history=history,
                assembly_manifest={k: assembly_file[k] for k in ['path', 'sha256']},
                endpoint_manifest={k: endpoints_file[k] for k in ['path', 'sha256']})
target = manifest['target']
target.update(source=str(repaired_path), source_sha256=NEW_SOURCE_SHA,
              compile_source=str(OUT / 'overlay' / Path(*MODULE.split('.')).with_suffix('.lean')),
              object=str(OUT / 'overlay' / Path(*MODULE.split('.')).with_suffix('.olean')))
transport = []
for entry in manifest['imports']:
    for kind, extension in [('source', '.lean'), ('object', '.olean')]:
        old_path = Path(entry[kind])
        destination = OUT / 'overlay' / Path(*entry['module'].split('.')).with_suffix(extension)
        item = write(destination, checked(old_path, entry[kind + '_sha256']))
        transport.append({'destination': str(destination), 'existing_source': str(old_path),
                          'sha256': item['sha256'], 'bytes': item['bytes'], 'module': entry['module'], 'role': kind})
        entry[kind] = str(destination)
write(Path(target['compile_source']), repaired)
assert not Path(target['object']).exists()
input_file = write(OUT / 'input_manifest.json', json_bytes(manifest))

old_tree = ast.parse(original_gate)
original_verifier = next(ast.get_source_segment(original_gate, n) for n in old_tree.body
                         if isinstance(n, ast.FunctionDef) and n.name == 'verify_assembly')
failed_verifier = original_verifier.replace('def verify_assembly(assembly):', 'def verify_failed_assembly(assembly):')
failed_verifier = failed_verifier.replace('SOURCE_SHA', 'FAILED_SOURCE_SHA').replace('ASSEMBLY_SHA', 'FAILED_ASSEMBLY_SHA')
repair_verifier = (OUT / 'repair_assembly_hook.py.txt').read_text().rstrip()
gate = original_gate.replace('import contextlib\n', 'import contextlib\nimport difflib\n', 1)
gate = gate.replace("OUT = ROOT / 'evidence/continuation_v2_gate'", "OUT = ROOT / 'evidence/continuation_v2_repair_gate'", 1)
for name, old_sha, new_sha in [('INPUT_SHA', OLD_INPUT_SHA, input_file['sha256']),
                              ('ENDPOINTS_SHA', OLD_ENDPOINTS_SHA, endpoints_file['sha256']),
                              ('SOURCE_SHA', OLD_SOURCE_SHA, NEW_SOURCE_SHA),
                              ('ASSEMBLY_SHA', OLD_ASSEMBLY_SHA, assembly_file['sha256'])]:
    old_binding = name + " = '" + old_sha + "'"
    assert gate.count(old_binding) == 1
    gate = gate.replace(old_binding, name + " = '" + new_sha + "'", 1)
constants = ''.join(name + " = '" + value + "'\n" for name, value in [
    ('FAILED_CONTROLLER_SHA', OLD_CONTROLLER_SHA), ('FAILED_ASSEMBLY_SHA', OLD_ASSEMBLY_SHA),
    ('FAILED_SOURCE_SHA', OLD_SOURCE_SHA), ('FAILED_INPUT_SHA', OLD_INPUT_SHA),
    ('REPAIR_PATCH_SHA', PATCH_SHA), ('SOURCE_REVIEW_SHA', ROOT_REVIEW_SHA)])
gate = gate.replace("DEPENDENCIES = ROOT / 'evidence/runtime_recovery/suffix_dependencies.json'", constants +
                    "DEPENDENCIES = ROOT / 'evidence/runtime_recovery/suffix_dependencies.json'", 1)
assert gate.count(original_verifier) == 1
gate = gate.replace(original_verifier, failed_verifier + '\n\n\n' + repair_verifier, 1)
new_tree = ast.parse(gate)
old_functions = {n.name: ast.get_source_segment(original_gate, n) for n in old_tree.body if isinstance(n, ast.FunctionDef)}
new_functions = {n.name: ast.get_source_segment(gate, n) for n in new_tree.body if isinstance(n, ast.FunctionDef)}
changed = sorted(name for name, code in old_functions.items() if new_functions.get(name) != code)
assert changed == ['verify_assembly']
assert set(new_functions) - set(old_functions) == {'verify_failed_assembly'}
gate_file = write(OUT / 'gate.py', gate.encode())
delta = ''.join(difflib.unified_diff(original_gate.splitlines(keepends=True), gate.splitlines(keepends=True),
                                   fromfile='frozen223/gate.py', tofile='repair001/gate.py'))
delta_file = write(OUT / 'controller_binding_delta.diff', delta.encode())
identities = {'module': MODULE, 'controller_sha256': gate_file['sha256'], 'source_sha256': NEW_SOURCE_SHA,
              'input_manifest_sha256': input_file['sha256'], 'assembly_sha256': assembly_file['sha256'],
              'endpoint_manifest_sha256': endpoints_file['sha256'], 'limits': original_input['limits']}
request = dict(identities, schema='p196-v2-repair-gate-independent-review-request-v1',
               status='PENDING_INDEPENDENT_GATE_BINDING_REVIEW', native_processes_launched=0,
               source_review={'path': str(ROOT / 'completewidth/revisions/root_source_repair_review.json'), 'sha256': ROOT_REVIEW_SHA},
               changed_original_functions=changed, added_functions=['verify_failed_assembly'],
               unchanged_original_functions=sorted(set(old_functions) - set(changed)),
               original_controller_sha256=OLD_CONTROLLER_SHA, controller_diff=delta_file,
               required_review_path=str(OUT / 'delta_review.json'), proof_credit=0)
write(OUT / 'review_request.json', json_bytes(request))
write(OUT / 'accepted_overlay_copy_inventory.json', json_bytes({
    'schema': 'p196-v2-repair-exact-accepted-overlay-copies-v1', 'pair_count': 155,
    'source_object_files': 310, 'accepted_rebuilds': 0, 'accepted_replays': 0,
    'old_overlay_unchanged': True, 'files': transport}))
required = {}

def require(path, sha256, role):
    path = Path(path); data = checked(path, sha256)
    if str(path) not in required:
        required[str(path)] = {'destination': str(path), 'expected_bytes': len(data),
                               'expected_sha256': sha256, 'roles': []}
    required[str(path)]['roles'].append(role)

for path, sha256, role in [(OUT / 'gate.py', gate_file['sha256'], 'repair_controller'),
                          (OUT / 'assembly.json', assembly_file['sha256'], 'repair_assembly'),
                          (OUT / 'endpoints.json', endpoints_file['sha256'], 'repair_endpoints'),
                          (OUT / 'input_manifest.json', input_file['sha256'], 'repair_input_manifest'),
                          (repaired_path, NEW_SOURCE_SHA, 'repaired_original_source'),
                          (Path(target['compile_source']), NEW_SOURCE_SHA, 'repaired_compile_source'),
                          (ROOT / 'evidence/runtime_recovery/suffix_dependencies.json',
                           '3ace14248f2572eb2981d5836fa8d2d71675cd64d7542bcad5d332a17d129527', 'accepted_dependency_manifest')]:
    require(path, sha256, role)
for item in history:
    require(item['original'], item['sha256'], 'preserved_original')
    require(item['snapshot'], item['sha256'], 'preserved_snapshot')
for item in original_assembly['original_fragments']:
    require(item['source'], item['source_sha256'], 'failed_fragment_source')
    require(item['snapshot'], item['source_sha256'], 'failed_fragment_snapshot')
for item in original_assembly['frozen4_after'].values():
    require(item['source'], item['source_sha256'], 'frozen_original_target_source')
    require(item['object'], item['object_sha256'], 'frozen_original_target_object')
bridge = ROOT / 'evidence/short_gate'
for name in ['replay-EightBulkCompleteWidthBridge-attempt001.json',
             'replay-EightBulkCompleteWidthBridge-attempt001.log',
             'audit-EightBulkCompleteWidthBridge-group00-attempt001.json',
             'audit-EightBulkCompleteWidthBridge-group00-attempt001.log',
             'audits/audit-EightBulkCompleteWidthBridge-group00-attempt001.lean']:
    path = bridge / name; require(path, digest(path.read_bytes()), 'accepted_bridge_evidence')
inventory = {'schema': 'p196-v2-repair-required-restore-files-v1', 'status': 'GATE_REVIEW_PENDING',
             'identities': identities, 'files': sorted(required.values(), key=lambda x: x['destination']),
             'accepted_overlay_pairs': 155, 'accepted_overlay_files_listed_separately': 310,
             'accepted_overlay_inventory': str(OUT / 'accepted_overlay_copy_inventory.json'),
             'future_independent_review_destination': str(OUT / 'delta_review.json'),
             'native_processes_launched': 0, 'new_target_object_included': False}
write(OUT / 'required_restore_files.json', json_bytes(inventory))
checked(OLD / 'gate.py', OLD_CONTROLLER_SHA)
checked(original_assembly['source'], OLD_SOURCE_SHA)
print(json.dumps({'status': 'REPAIR_GATE_BINDING_PREPARED_NO_NATIVE', 'identities': identities,
                  'changed_original_functions': changed, 'added_functions': ['verify_failed_assembly'],
                  'required_non_import_destinations': len(required), 'accepted_pairs': 155,
                  'native_processes_launched': 0}, sort_keys=True))
