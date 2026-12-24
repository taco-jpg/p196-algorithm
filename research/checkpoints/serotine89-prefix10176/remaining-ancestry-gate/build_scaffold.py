#!/usr/bin/env python3
"""Generate the inactive 1/2 consumer from pinned 2/4 runtime policies and original receipts."""
from pathlib import Path
import hashlib, json, zipfile

PACKET = Path(__file__).resolve().parent
REPO = PACKET.parents[3]
BASE = PACKET.parent
OLD = BASE / 'fourth-chain-gate'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
TRANSPORT = 'P196.Prefix10171.Branch1279.PhysicalTransport'
GROWING = 'P196.Prefix10176.GrowingPredecessorFourth'
TARGET = 'P196.Prefix10176.RemainingPredecessorFourth'
ORIGINAL = Path('/tmp/r89-fourth-chain-original.zip')
PORTABLE = BASE / 'accepted-51678482564/proof-evidence.zip'

def digest(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_text())
def write(name, value):
    (PACKET / name).write_text(json.dumps(value, indent=2) + '\n')
def change(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)

preflight = (OLD / 'preflight_inputs.py').read_text()
controller = (OLD / 'verify_fourth_chain.py').read_text()
assert digest(preflight.encode()) == 'ba09f43400273cd85002c0ebaefb8e2a613023ed646e873f748b85318bb1022f'
assert digest(controller.encode()) == '56be62995fa45423488e3f18f59e5605bbf87e4fca3920bf961c7244a3d2082c'
assert ORIGINAL.stat().st_size == 12034358
assert digest(ORIGINAL.read_bytes()) == 'e818fb7ecb37d747194dee14a19e950e24b9fb445982d47ba8d8c5eda52aed1e'
assert PORTABLE.stat().st_size == 958891
assert digest(PORTABLE.read_bytes()) == '4f2f33377d7db1d0be1f1352b7dd097a40edb877200ba990841cc229d1d9f2c9'
intake = read(BASE / 'nine-fourth/dependency-intake.json')
old_plan = read(OLD / 'plan.json')
source = BASE / '7114-remaining-ancestry/RemainingPredecessorFourth.lean.txt'
audit = BASE / '7114-remaining-ancestry/RemainingPredecessorFourth.expected-audit.lean.txt'
assert len(source.read_bytes()) == 7055
assert digest(source.read_bytes()) == '9d0d3f2cdadf099b4b3e2f3d5be634ae76c4d681be994639a990f7528f697d60'
assert len(audit.read_bytes()) == 2695
assert digest(audit.read_bytes()) == '68f2e7781651fb8b0fa0f17d1f9b8c08f1b3f19915943238e62e3c40bc21f932'

members = [
    'work/sources/P196/Prefix10176/GrowingPredecessorFourth.lean',
    'work/module-objects/P196/Prefix10176/GrowingPredecessorFourth.olean',
    'work/audits/GrowingPredecessorFourthAudit.lean', 'result.json', 'runtime.json']
members += ['02-GrowingPredecessorFourth/' + stage + suffix
            for stage in ('compile', 'replay', 'audit')
            for suffix in ('.json', '.stdout.log', '.stderr.log')]
with zipfile.ZipFile(ORIGINAL) as original, zipfile.ZipFile(PORTABLE) as portable:
    assert len(original.namelist()) == 99
    blobs = {}
    for name in members:
        assert original.namelist().count(name) == portable.namelist().count(name) == 1
        assert original.read(name) == portable.read(name)
        blobs[name] = original.read(name)
    original_bindings = json.loads(original.read('artifact-bindings.json'))
    for name, raw in blobs.items(): assert original_bindings['files'][name] == digest(raw)
result = json.loads(blobs['result.json'])
assert digest(blobs['result.json']) == '3715da0607680b541b26ac073b74d201a52c8e7da43bd786f76b3314cb8fe3de'
assert result['status'] == 'TWO_MODULE_FOUR_ENDPOINTS_STRICT_PASS'
assert result['source_commit'] == '6c8806568da1a5ccd47e4f3f9e254bdfab9dbc73'
target = result['targets'][1]
assert target['module'] == GROWING
assert target['object_sha256'] == 'd87c3d1732ac68060dc0a7a61506a965da4d7429575f4fbcde04a8644840bc9d'
assert len(blobs[members[1]]) == 820824
pins = {}
for item in intake['modules']:
    pins[item['module']] = {kind + '_sha256': item[kind]['sha256'] if item[kind] else None
                           for kind in ('source', 'object', 'trace')}
for name in ('ninefourth-intake.json', 'furthergrowth-intake.json'):
    item = read(OLD / name)
    pins[item['module']] = {kind + '_sha256': item[kind + '_sha256'] for kind in ('source', 'object')}
    pins[item['module']]['trace_sha256'] = None
context_targets = {}
for record, frozen in zip(result['targets'], old_plan['modules']):
    assert record['module'] == frozen['module']
    assert record['source_sha256'] == frozen['source']['sha256']
    assert record['endpoints'] == frozen['endpoints']
    context_targets[record['module']] = {
        'source_sha256': record['source_sha256'], 'object_sha256': record['object_sha256'],
        'object_bytes': record['stages'][0]['object_bytes'], 'endpoints': record['endpoints']}
growing = {
    'schema': 'p196.accepted-growing-original-global-context.v1',
    'status': 'ACCEPTED_ORIGINAL_GLOBAL_TWO_MODULE_FOUR_ENDPOINTS',
    'module': GROWING, 'expected_selected_members': 14,
    'archive': {'repository_path': str(PORTABLE.relative_to(REPO)), 'bytes': PORTABLE.stat().st_size,
                'sha256': digest(PORTABLE.read_bytes()), 'git_blob': '4a3f172771af7e0e654591526019e60479a0900c',
                'format': 'zip', 'carrier_commit': '173a2ac325fefae5c90e3fba01ecb29dd22607ec',
                'carrier_tree': '0e38c6b43623987b98071ce340e7853b1562f7b6'},
    'provenance': {'producing_commit': result['source_commit'], 'run_id': 51678482564,
                   'job_id': 159747842035, 'artifact_id': 17805512113,
                   'original_artifact_bytes': ORIGINAL.stat().st_size,
                   'original_artifact_sha256': digest(ORIGINAL.read_bytes())},
    'source_member': members[0], 'object_member': members[1], 'audit_member': members[2],
    'result_member': 'result.json', 'runtime_member': 'runtime.json',
    'stage_prefix': '02-GrowingPredecessorFourth',
    'source_sha256': digest(blobs[members[0]]), 'object_sha256': digest(blobs[members[1]]),
    'object_bytes': len(blobs[members[1]]), 'audit_sha256': digest(blobs[members[2]]),
    'trace': None, 'accepted_key': None, 'endpoints': target['endpoints'],
    'members': {name: {'bytes': len(raw), 'sha256': digest(raw)} for name, raw in blobs.items()},
    'producer_context': {'required_result_status': result['status'],
                         'ordered_targets': [r['module'] for r in result['targets']],
                         'targets': context_targets, 'accepted_import_pins': pins},
    'review_scope': 'Original global two-module/four-endpoint success; direct byte intake only Growing 14 members. No new native execution.'}
write('growing-intake.json', growing)
plan = {
    'schema': 'p196-one-module-two-endpoint-remaining-ancestry-v1',
    'status': 'FROZEN_SOURCE_ONLY', 'toolchain': old_plan['toolchain'],
    'expected_module_count': 1, 'expected_endpoint_count': 2,
    'dependency_intake': old_plan['dependency_intake'],
    'growing_intake': {'path': 'growing-intake.json', 'sha256': digest((PACKET / 'growing-intake.json').read_bytes())},
    'accepted_project_modules': [FOUNDATION, TRANSPORT, GROWING],
    'modules': [{'module': TARGET, 'endpoints': [TARGET + '.physical_6314_predecessor_fourth_cases',
                                               TARGET + '.physical_689_predecessor_fourth_cases'],
                 'direct_imports': [GROWING],
                 'source': {'path': str(source.relative_to(REPO)), 'bytes': 7055,
                            'sha256': digest(source.read_bytes()), 'git_blob': '79df5c8323b5571f4f95af5b4c1828c4110ffc61'},
                 'audit': {'path': str(audit.relative_to(REPO)), 'bytes': 2695,
                           'sha256': digest(audit.read_bytes()), 'git_blob': '96cca41b07789a4d9a5676e6703ec3dc9afbb138'}}],
    'original_dependency_proofs': 0}
write('plan.json', plan)

header, tail = preflight.split('def load_accepted_ninefourth(', 1)
body = 'def preflight(' + tail.split('def preflight(', 1)[1]
header = change(header, 'Exact four-import intake for two new modules.', 'Exact three-import intake for one new module.')
header = change(header, "FURTHER = 'P196.Prefix10176.FurtherGrowthBound'\nNINEFOURTH = 'P196.Prefix10176.NineFourth'", "GROWING = '" + GROWING + "'\nTARGET = '" + TARGET + "'")
header = change(header, "INITIAL_PLAN['expected_module_count'] == 2", "INITIAL_PLAN['expected_module_count'] == 1")
header = change(header, "INITIAL_PLAN['expected_endpoint_count'] == 4", "INITIAL_PLAN['expected_endpoint_count'] == 2")
header = change(header, "{'PENDING_FINAL_SOURCE_FREEZE', 'FROZEN_SOURCE_ONLY'}", "{'FROZEN_SOURCE_ONLY'}")
header = change(header, "TARGETS == ['P196.Prefix10176.FourthChain7114', 'P196.Prefix10176.GrowingPredecessorFourth']", 'TARGETS == [TARGET]')
body = change(body, "plan['expected_module_count'] == 2 and plan['expected_endpoint_count'] == 4", "plan['expected_module_count'] == 1 and plan['expected_endpoint_count'] == 2")
body = change(body, "([FURTHER] if target == TARGETS[0] else [TRANSPORT])", '[GROWING]')
start = body.index("    nine_path = bound(PACKET, plan['ninefourth_intake'])")
end = body.index('    destinations = materialize_selected', start)
body = body[:start] + """    growing_path = bound(PACKET, plan['growing_intake']); growing = read(growing_path)
    growing_blobs, growing_archive, growing_acceptance = load_accepted_growing(growing, rules, intake, identity)
    blobs.update(growing_blobs); archives['growing_accepted'] = growing_archive
    assert len(blobs) == 34
""" + body[end:]
start = body.index("    dependencies.append({'module': NINEFOURTH,")
end = body.index('    packet_bindings = {}', start)
body = body[:start] + """    dependencies.append({'module': GROWING,
                         'source_path': str(destinations[('growing_accepted', growing['source_member'])]),
                         'source_sha256': growing['source_sha256'],
                         'object_path': str(destinations[('growing_accepted', growing['object_member'])]),
                         'object_sha256': growing['object_sha256'], 'trace_path': None, 'trace_sha256': None,
                         'acceptance': growing_acceptance})
    assert len(dependencies) == 3
    assert [item['module'] for item in dependencies] == plan['accepted_project_modules'] == [FOUNDATION, TRANSPORT, GROWING]
""" + body[end:]
body = change(body, "'targets': TARGETS, 'endpoint_count': 4", "'targets': TARGETS, 'endpoint_count': 2")
(PACKET / 'preflight_inputs.py').write_text(header + (PACKET / 'growing_loader.fragment.py').read_text() + '\n\n' + body)
controller = change(controller, 'Two new direct Lean modules; the four accepted imports are never rebuilt or replayed.',
                    'One new direct Lean module; the three accepted imports are never rebuilt or replayed.')
controller = change(controller, "'accepted_import_count':4,'new_endpoint_count':4", "'accepted_import_count':3,'new_endpoint_count':2")
controller = change(controller, "receipt['new_compiles']==receipt['new_replays']==receipt['new_imported_audits']==2", "receipt['new_compiles']==receipt['new_replays']==receipt['new_imported_audits']==1")
controller = change(controller, 'TWO_MODULE_FOUR_ENDPOINTS_STRICT_PASS', 'ONE_MODULE_TWO_ENDPOINTS_STRICT_PASS')
controller = change(controller, 'r89-fourth-chain-evidence', 'r89-remaining-ancestry-evidence')
(PACKET / 'verify_remaining_ancestry.py').write_text(controller)
workflow = (OLD / 'workflow.yml.txt').read_text()
workflow = change(workflow, 'Strict Serotine89 correlated fourth columns', 'Strict Serotine89 remaining fourth ancestors')
workflow = workflow.replace('p196-r89-fourth-chain-strict', 'p196-r89-remaining-ancestry-strict')
workflow = workflow.replace('/fourth-chain-gate/', '/remaining-ancestry-gate/')
workflow = workflow.replace('verify_fourth_chain.py', 'verify_remaining_ancestry.py')
workflow = workflow.replace('r89-fourth-chain-evidence', 'r89-remaining-ancestry-evidence')
workflow = workflow.replace('r89-fourth-chain-strict', 'r89-remaining-ancestry-strict')
workflow = change(workflow,
    '            /research/checkpoints/serotine89-prefix10176/new7114-fourth-chain/\n            /research/checkpoints/serotine89-prefix10176/7114-fourth-ancestry/',
    '            /research/checkpoints/serotine89-prefix10176/7114-remaining-ancestry/')
workflow = change(workflow,
    '            /research/checkpoints/serotine89-prefix10176/accepted-51672763206/proof-evidence.zip\n            /research/checkpoints/serotine89-prefix10176/accepted-51673662590/proof-evidence.zip',
    '            /' + str(PORTABLE.relative_to(REPO)))
(PACKET / 'workflow.yml.txt').write_text(workflow)
print(json.dumps({'status': 'INACTIVE_GATE_GENERATED', 'new_modules': 1, 'new_endpoints': 2,
                  'accepted_project_imports': 3, 'selected_original_members': 34,
                  'native_invocations': 0, 'plan_sha256': digest((PACKET / 'plan.json').read_bytes())}))
