#!/usr/bin/env python3
"""Prepare a held 2-import/1-target gate from the original accepted NineFourth packet."""
from pathlib import Path
import ast, difflib, hashlib, json

PACKET = Path(__file__).resolve().parent
BASE = PACKET.parent
REPO = PACKET.parents[3]
TARGET = 'P196.Prefix10176.OnePredecessorSixHeads'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
TRANSPORT = 'P196.Prefix10171.Branch1279.PhysicalTransport'
ENDPOINT = TARGET + '.physical_one_predecessor_six_heads'
def sha(raw): return hashlib.sha256(raw).hexdigest()
def git_blob(raw): return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
def read(path): return json.loads(path.read_text())
def write(name, value): (PACKET / name).write_text(json.dumps(value, indent=2) + '\n')
def change(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)
def funcs(text): return {n.name: ast.dump(n, include_attributes=False) for n in ast.parse(text).body if isinstance(n, ast.FunctionDef)}
def segment(text, start, end): return text[text.index(start):text.index(end)]

old_preflight = (BASE / 'preflight_inputs.py').read_text()
old_controller = (BASE / 'verify_ninefourth.py').read_text()
old_workflow = (BASE / 'sparse-seventeen-forward-gate/workflow.yml.txt').read_text()
assert sha(old_preflight.encode()) == 'd4f8fafcff278fdafacabb2d9f9f14f98966e7d15caa7f88fbb9c7a94e296dac'
assert sha(old_controller.encode()) == 'a623f89a01d15f56547e113ab23b53ae9c40482dafa58687387fdab9e9542460'
assert sha(old_workflow.encode()) == '3076b712ee499e405ca55fb4c8d63c604f27e3bfb55e9e059090ef69a4e7157d'
source = BASE / '7114-one-predecessor/OnePredecessorSixHeads.lean.txt'
audit = BASE / '7114-one-predecessor/OnePredecessorSixHeads.expected-audit.lean.txt'
review = BASE / '7114-one-predecessor/OnePredecessorSixHeads.scalar-agent-review.json'
assert source.stat().st_size == 13597 and sha(source.read_bytes()) == 'c2b8204c9380fc21137e9d6f1f503c519132053a6ac5e806d78b00c52d936878'
assert audit.stat().st_size == 1959 and sha(audit.read_bytes()) == '6cda43c573f75fc4bee629c1bcd18044be45e411f87b3c4c11d1b4b546cd8344'
assert sha(review.read_bytes()) == '684e42282734507c7b41056e6fcf5f7c5723ae29963a5bf78afac7894211f848'
prior_review = read(review)
assert prior_review['status'] == 'PASS_STATIC_CONTRACT' and prior_review['blockers'] == []
intake_path = BASE / 'nine-fourth/dependency-intake.json'
assert sha(intake_path.read_bytes()) == 'f27e3aee4b63636608100664f8c00272ea13492cef8e416e363fd088887dccf5'
intake = read(intake_path)
def source_spec(path):
    raw = path.read_bytes()
    return {'path': str(path.relative_to(REPO)), 'bytes': len(raw), 'sha256': sha(raw), 'git_blob': git_blob(raw)}
plan = {
    'schema': 'p196.one-predecessor-six-heads-plan.v1', 'status': 'FROZEN_SOURCE_ONLY',
    'toolchain': 'leanprover/lean4:v4.19.0', 'target': TARGET,
    'source': source_spec(source), 'audit': source_spec(audit), 'endpoints': [ENDPOINT],
    'direct_imports': [TRANSPORT], 'accepted_project_modules': [FOUNDATION, TRANSPORT],
    'dependency_intake': {'path': str(intake_path.relative_to(REPO)), 'sha256': sha(intake_path.read_bytes())},
    'source_review': {'path': str(review.relative_to(REPO)), 'sha256': sha(review.read_bytes()), 'status': prior_review['status']},
    'scope': {'new_target_modules': 1, 'new_endpoints': 1, 'accepted_project_imports': 2,
              'selected_original_members': 20, 'accepted_dependency_compiles': 0, 'accepted_dependency_replays': 0,
              'new_target_compiles': 1, 'new_target_same_object_replays': 1, 'explicit_imported_expected_type_audits': 1,
              'explicit_expected_type_examples': 1, 'named_expected_type_arguments': 8,
              'runtime_rebuilds': 0, 'new_target_acceptance_claim': False}}
write('plan.json', plan)

preflight = change(old_preflight, 'REPO = PACKET.parents[2]', 'REPO = PACKET.parents[3]')
preflight = change(preflight, "TARGET = 'P196.Prefix10176.NineFourth'", "TARGET = '" + TARGET + "'")
preflight = change(preflight, "len(INITIAL_PLAN['endpoints']) == len(set(INITIAL_PLAN['endpoints'])) == 3", "len(INITIAL_PLAN['endpoints']) == len(set(INITIAL_PLAN['endpoints'])) == 1")
preflight = change(preflight, "intake_path = bound(PACKET, plan['dependency_intake'])", "intake_path = bound(REPO, plan['dependency_intake'])")
preflight = change(preflight, "source = bound(PACKET, plan['source']); audit = bound(PACKET, plan['audit'])", "source = bound(REPO, plan['source']); audit = bound(REPO, plan['audit'])")
preflight = change(preflight, "len(re.findall(r'^[ \\t]*example\\b', audit_clean, re.M)) == 3", "len(re.findall(r'^[ \\t]*example\\b', audit_clean, re.M)) == 1")
preflight = change(preflight, "for p in [*archives.values(), identity_path, rules_path]: packet_bindings[str(p)] = sha(p)",
                   "for p in [*archives.values(), identity_path, rules_path, source, audit, intake_path]: packet_bindings[str(p)] = sha(p)")
preflight = change(preflight, "'dependencies': dependencies, 'targets': TARGETS, 'endpoint_count': 3", "'dependencies': dependencies, 'targets': TARGETS, 'endpoint_count': 1")
(PACKET / 'preflight_inputs.py').write_text(preflight)
controller = change(old_controller, 'REPO=PACKET.parents[2]', 'REPO=PACKET.parents[3]')
controller = change(controller, "'accepted_import_count':2,'new_endpoint_count':3", "'accepted_import_count':2,'new_endpoint_count':1")
controller = change(controller, 'ONE_MODULE_THREE_ENDPOINTS_STRICT_PASS', 'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS')
controller = change(controller, 'r89-ninefourth-evidence', 'r89-one-predecessor-evidence')
(PACKET / 'verify_one_predecessor.py').write_text(controller)

workflow = old_workflow.replace('Strict Serotine89 sparse-seventeen forward', 'Strict Serotine89 one predecessor six heads')
workflow = workflow.replace('sparse-seventeen-forward', 'one-predecessor').replace('verify_sparse_seventeen_forward.py', 'verify_one_predecessor.py')
for archive in ('accepted-51672763206', 'accepted-51673662590', 'accepted-51678482564'):
    workflow = change(workflow, '            /research/checkpoints/serotine89-prefix10176/' + archive + '/proof-evidence.zip\n', '')
(PACKET / 'workflow.yml.txt').write_text(workflow)

old_funcs, new_funcs = funcs(old_preflight), funcs(preflight)
unchanged = [name for name in old_funcs if name != 'preflight']
assert all(old_funcs[name] == new_funcs[name] for name in unchanged)
assert segment(old_preflight, '    blobs = load_selected(intake, archives)', '    packet_bindings = {}') == segment(preflight, '    blobs = load_selected(intake, archives)', '    packet_bindings = {}')
old_control, new_control = funcs(old_controller), funcs(controller)
runtime_names = ['write', 'now', 'modpath', 'check_frozen', 'axiom_output', 'stage', 'runtime', 'collect']
assert all(old_control[name] == new_control[name] for name in runtime_names)
patch = ''
for old_name, new_name, before, after in (
        ('../preflight_inputs.py', 'preflight_inputs.py', old_preflight, preflight),
        ('../verify_ninefourth.py', 'verify_one_predecessor.py', old_controller, controller),
        ('../sparse-seventeen-forward-gate/workflow.yml.txt', 'workflow.yml.txt', old_workflow, workflow)):
    patch += ''.join(difflib.unified_diff(before.splitlines(True), after.splitlines(True), fromfile=old_name, tofile=new_name))
(PACKET / 'transport-delta.patch').write_text(patch)
write('transport-delta.json', {
    'status': 'HELD_MINIMAL_TWO_IMPORT_SPECIALIZATION',
    'baseline': {'preflight_path': str((BASE / 'preflight_inputs.py').relative_to(REPO)), 'preflight_sha256': sha(old_preflight.encode()),
                 'controller_path': str((BASE / 'verify_ninefourth.py').relative_to(REPO)), 'controller_sha256': sha(old_controller.encode()),
                 'workflow_path': str((BASE / 'sparse-seventeen-forward-gate/workflow.yml.txt').relative_to(REPO)), 'workflow_sha256': sha(old_workflow.encode())},
    'preflight_sha256': sha(preflight.encode()), 'controller_sha256': sha(controller.encode()), 'workflow_sha256': sha(workflow.encode()),
    'unchanged_preflight_functions': unchanged, 'unchanged_controller_functions': runtime_names,
    'foundation_transport20_receipt_and_dependency_block_verbatim': True,
    'changes': ['Target namespace and endpoint/example counts3 to1.',
                'New nested packet resolves repository root at parents[3].',
                'Source/audit/intake paths resolve from repository; external input paths explicitly remain frozen.',
                'Single-target original audit_path controller interface retained.',
                'Success/evidence labels changed; import count remains2.',
                'Archived workflow names changed and three unreachable accepted ZIP paths removed.'],
    'native_invocations': 0, 'old20_loader_executed': False, 'full_preflight_executed': False,
    'materializations': 0, 'registry_changes': 0, 'workflow_activated': False, 'ref_mutations': 0, 'source_edits': 0})

wanted = {}
def add(entry):
    if entry is not None: wanted[(entry['archive_id'], entry['member'])] = entry
foundation, transport = intake['modules']
for item in (foundation, transport):
    for kind in ('source', 'object', 'trace'): add(item[kind])
add(foundation['acceptance']['receipt'])
accepted = transport['acceptance']
for kind in ('summary', 'audit_source', 'gate_plan', 'controller', 'original_runtime'): add(accepted[kind])
for stage in accepted['successful_stages']:
    add(stage['receipt'])
    for stream in stage['streams'].values(): add(stream)
assert len(wanted) == 20
write('selected-inputs.json', {'status': 'HELD_ORIGINAL20_DESCRIPTOR_SELECTION', 'accepted_modules': [FOUNDATION, TRANSPORT],
    'member_count': 20, 'counts': {'foundation_existing_tar': 4, 'transport_portable': 16},
    'archives': {name: intake['archives'][name] for name in ('foundation_existing_tar', 'transport_portable')},
    'members': [wanted[k] for k in sorted(wanted)], 'archive_reads': 0, 'native_invocations': 0})
write('HELD.json', {'status': 'HELD', 'reason': 'Separate prepared gate; root owns publication and activation after current NextColumns.',
    'target_module': TARGET, 'endpoint_count': 1, 'expected_audit_arguments': 8, 'accepted_import_count': 2,
    'selected_original_members': 20, 'workflow_archive': 'workflow.yml.txt',
    'prospective_live_workflow': '.github/workflows/research-r89-one-predecessor-strict.yml',
    'live_workflow_installed': False, 'native_invocations': 0, 'old_dependency_proof_executions': 0,
    'external_writes': 0, 'registry_changes': 0})
print(json.dumps({'status': 'HELD_PACKET_PREPARED', 'source_sha256': plan['source']['sha256'],
                  'plan_sha256': sha((PACKET / 'plan.json').read_bytes()), 'native_invocations': 0, 'old20_loader_executed': False}))
