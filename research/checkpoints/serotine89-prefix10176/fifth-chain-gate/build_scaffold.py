#!/usr/bin/env python3
"""Generate an inactive Fifth consumer with original FourthChain evidence intake."""
from pathlib import Path
import hashlib, json, zipfile
PACKET = Path(__file__).resolve().parent
BASE = PACKET.parent
REPO = PACKET.parents[3]
OLD = BASE / 'fourth-chain-gate'
REMAINING = BASE / 'remaining-ancestry-gate'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
TRANSPORT = 'P196.Prefix10171.Branch1279.PhysicalTransport'
NINE = 'P196.Prefix10176.NineFourth'
FURTHER = 'P196.Prefix10176.FurtherGrowthBound'
FOURTH = 'P196.Prefix10176.FourthChain7114'
TARGET = 'P196.Prefix10176.FifthChain7114'
PORTABLE = BASE / 'accepted-51678482564/proof-evidence.zip'
ORIGINAL = Path('/tmp/r89-fourth-chain-original.zip')
def digest(raw): return hashlib.sha256(raw).hexdigest()
def read(path): return json.loads(path.read_text())
def write(name, value): (PACKET / name).write_text(json.dumps(value, indent=2) + '\n')
def change(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)

preflight = (OLD / 'preflight_inputs.py').read_text()
controller = (OLD / 'verify_fourth_chain.py').read_text()
loader = (REMAINING / 'growing_loader.fragment.py').read_text()
assert digest(preflight.encode()) == 'ba09f43400273cd85002c0ebaefb8e2a613023ed646e873f748b85318bb1022f'
assert digest(controller.encode()) == '56be62995fa45423488e3f18f59e5605bbf87e4fca3920bf961c7244a3d2082c'
assert digest(loader.encode()) == '721d38658d20a8f57d6143d4ff46c08d755472929ecb2657de2d92acc887201c'
assert digest(PORTABLE.read_bytes()) == '4f2f33377d7db1d0be1f1352b7dd097a40edb877200ba990841cc229d1d9f2c9'
assert PORTABLE.stat().st_size == 958891
assert digest(ORIGINAL.read_bytes()) == 'e818fb7ecb37d747194dee14a19e950e24b9fb445982d47ba8d8c5eda52aed1e'
old_plan = read(OLD / 'plan.json')
growing = read(REMAINING / 'growing-intake.json')
members = ['work/sources/P196/Prefix10176/FourthChain7114.lean',
           'work/module-objects/P196/Prefix10176/FourthChain7114.olean',
           'work/audits/FourthChain7114Audit.lean', 'result.json', 'runtime.json']
members += ['01-FourthChain7114/' + stage + suffix for stage in ('compile', 'replay', 'audit')
            for suffix in ('.json', '.stdout.log', '.stderr.log')]
with zipfile.ZipFile(ORIGINAL) as original, zipfile.ZipFile(PORTABLE) as portable:
    blobs = {}
    bindings = json.loads(original.read('artifact-bindings.json'))['files']
    for name in members:
        assert original.namelist().count(name) == portable.namelist().count(name) == 1
        raw = original.read(name); assert portable.read(name) == raw
        assert digest(raw) == bindings[name]
        blobs[name] = raw
result = json.loads(blobs['result.json']); target = result['targets'][0]
assert result['status'] == 'TWO_MODULE_FOUR_ENDPOINTS_STRICT_PASS'
assert result['source_commit'] == '6c8806568da1a5ccd47e4f3f9e254bdfab9dbc73'
assert target['module'] == FOURTH
assert target['source_sha256'] == old_plan['modules'][0]['source']['sha256'] == digest(blobs[members[0]])
assert target['object_sha256'] == digest(blobs[members[1]]) == '22cf7a24187100786e5b7341170f34df24c01e087f8c462c81db055760b70b9e'
assert len(blobs[members[1]]) == 1921912
fourth = {
    'schema': 'p196.accepted-fourthchain-original-global-context.v1',
    'status': 'ACCEPTED_ORIGINAL_GLOBAL_TWO_MODULE_FOUR_ENDPOINTS', 'module': FOURTH,
    'expected_selected_members': 14, 'archive': growing['archive'], 'provenance': growing['provenance'],
    'source_member': members[0], 'object_member': members[1], 'audit_member': members[2],
    'result_member': 'result.json', 'runtime_member': 'runtime.json', 'stage_prefix': '01-FourthChain7114',
    'source_sha256': digest(blobs[members[0]]), 'object_sha256': digest(blobs[members[1]]),
    'object_bytes': len(blobs[members[1]]), 'audit_sha256': digest(blobs[members[2]]),
    'trace': None, 'accepted_key': None, 'endpoints': target['endpoints'],
    'members': {name: {'bytes': len(raw), 'sha256': digest(raw)} for name, raw in blobs.items()},
    'producer_context': growing['producer_context'],
    'review_scope': 'Original global two-module/four-endpoint success; direct byte intake only FourthChain14. No new native execution.'}
write('fourthchain-intake.json', fourth)
for name in ('ninefourth-intake.json', 'furthergrowth-intake.json'):
    (PACKET / name).write_bytes((OLD / name).read_bytes())
freeze_path = PACKET / 'source-freeze.json'
frozen = read(freeze_path) if freeze_path.exists() else None
if frozen is not None:
    assert frozen['module'] == TARGET
    assert frozen['endpoints'] == [TARGET + '.physical_fifth_chain_correlations']
    assert frozen['direct_imports'] == [FOURTH]
    for kind in ('source', 'audit'):
        spec = frozen[kind]; path = REPO / spec['path']
        assert path.stat().st_size == spec['bytes'] and digest(path.read_bytes()) == spec['sha256']
    modules = [frozen]
else:
    modules = [{'module': TARGET, 'endpoints': [TARGET + '.physical_fifth_chain_correlations'],
        'direct_imports': [FOURTH],
        'source': {'path': 'research/checkpoints/serotine89-prefix10176/7114-fifth-chain/FifthChain7114.lean.txt',
                   'bytes': None, 'sha256': None, 'git_blob': None},
        'audit': {'path': 'research/checkpoints/serotine89-prefix10176/7114-fifth-chain/FifthChain7114.expected-audit.lean.txt',
                  'bytes': None, 'sha256': None, 'git_blob': None}}]
plan = {
    'schema': 'p196-one-module-one-endpoint-fifth-chain-v1',
    'status': 'FROZEN_SOURCE_ONLY' if frozen else 'PENDING_FINAL_SOURCE_FREEZE',
    'toolchain': old_plan['toolchain'], 'expected_module_count': 1, 'expected_endpoint_count': 1,
    'dependency_intake': old_plan['dependency_intake'],
    'ninefourth_intake': old_plan['ninefourth_intake'],
    'furthergrowth_intake': old_plan['furthergrowth_intake'],
    'fourthchain_intake': {'path': 'fourthchain-intake.json', 'sha256': digest((PACKET / 'fourthchain-intake.json').read_bytes())},
    'accepted_project_modules': [FOUNDATION, TRANSPORT, NINE, FURTHER, FOURTH],
    'modules': modules, 'original_dependency_proofs': 0}
if not frozen:
    plan['pending'] = ['Final author endpoint/source/audit freeze with exact bytes, SHA256 and Git blob identities.',
                       'Reciprocal full-type source review before any workflow activation.']
write('plan.json', plan)

loader = loader.replace('load_accepted_growing', 'load_accepted_fourthchain')
loader = loader.replace('GROWING', 'FOURTHCHAIN')
loader = loader.replace('GrowingPredecessorFourth', 'FourthChain7114')
loader = loader.replace('growing_accepted', 'fourthchain_accepted')
loader = loader.replace('original_growing_target_with_global_producer_context', 'original_fourthchain_target_with_global_producer_context')
loader = loader.replace('Growing', 'FourthChain')
loader = loader.replace('02-FourthChain7114', '01-FourthChain7114')
loader = change(loader, "FOURTHCHAIN + '.physical_growth_fourth_cases'", "FOURTHCHAIN + '.physical_fourth_chain_correlations'")
loader = change(loader, "FOURTHCHAIN + '.physical_nongrowth_growth_fourth_cases'", "FOURTHCHAIN + '.canonical_orbit_fourth_chain_correlations'")
loader = change(loader, "context['ordered_targets'] == ['P196.Prefix10176.FourthChain7114', FOURTHCHAIN]", "context['ordered_targets'] == [FOURTHCHAIN, 'P196.Prefix10176.GrowingPredecessorFourth']")
loader = change(loader, "target = result['targets'][1]", "target = result['targets'][0]")
loader = change(loader, "rules.imports(data(spec['source_member']).decode()) == [TRANSPORT]", "rules.imports(data(spec['source_member']).decode()) == [FURTHER]")
loader = change(loader, 'def load_accepted_fourthchain(spec, rules, original_intake, identity):',
                'def load_accepted_fourthchain(spec, rules, original_intake, identity, nine_spec, further_spec):')
loader = change(loader, '    stages = []\n', """    for reused in (nine_spec, further_spec):
        actual = original_dependencies[reused['module']]
        assert actual['source_sha256'] == reused['source_sha256']
        assert actual['object_sha256'] == reused['object_sha256']
        assert actual['trace_sha256'] is None
    stages = []
""")
(PACKET / 'fourthchain_loader.fragment.py').write_text(loader)
preflight = change(preflight, 'Exact four-import intake for two new modules.', 'Exact five-import intake for one new module.')
preflight = change(preflight, "FURTHER = 'P196.Prefix10176.FurtherGrowthBound'", "FOURTHCHAIN = '" + FOURTH + "'\nTARGET = '" + TARGET + "'\nFURTHER = 'P196.Prefix10176.FurtherGrowthBound'")
preflight = change(preflight, "INITIAL_PLAN['expected_module_count'] == 2", "INITIAL_PLAN['expected_module_count'] == 1")
preflight = change(preflight, "INITIAL_PLAN['expected_endpoint_count'] == 4", "INITIAL_PLAN['expected_endpoint_count'] == 1")
preflight = change(preflight, "TARGETS == ['P196.Prefix10176.FourthChain7114', 'P196.Prefix10176.GrowingPredecessorFourth']", 'TARGETS == [TARGET]')
preflight = change(preflight, "len(item['endpoints']) == len(set(item['endpoints'])) == 2", "len(item['endpoints']) == len(set(item['endpoints'])) == 1")
preflight = change(preflight, 'def preflight(materialize=True):', loader + '\n\ndef preflight(materialize=True):')
preflight = change(preflight, "plan['expected_module_count'] == 2 and plan['expected_endpoint_count'] == 4", "plan['expected_module_count'] == 1 and plan['expected_endpoint_count'] == 1")
preflight = change(preflight, "([FURTHER] if target == TARGETS[0] else [TRANSPORT])", '[FOURTHCHAIN]')
preflight = change(preflight, "len(re.findall(r'^[ \\t]*example\\b', audit_clean, re.M)) == 2", "len(re.findall(r'^[ \\t]*example\\b', audit_clean, re.M)) == 1")
preflight = change(preflight, '    assert len(blobs) == 48\n', """    assert len(blobs) == 48
    fourth_path = bound(PACKET, plan['fourthchain_intake']); fourth = read(fourth_path)
    fourth_blobs, fourth_archive, fourth_acceptance = load_accepted_fourthchain(fourth, rules, intake, identity, nine, further)
    blobs.update(fourth_blobs); archives['fourthchain_accepted'] = fourth_archive
    assert len(blobs) == 62
""")
preflight = change(preflight, '    assert len(dependencies) == 4\n', """    assert len(dependencies) == 4
    dependencies.append({'module': FOURTHCHAIN,
                         'source_path': str(destinations[('fourthchain_accepted', fourth['source_member'])]),
                         'source_sha256': fourth['source_sha256'],
                         'object_path': str(destinations[('fourthchain_accepted', fourth['object_member'])]),
                         'object_sha256': fourth['object_sha256'], 'trace_path': None, 'trace_sha256': None,
                         'acceptance': fourth_acceptance})
    assert len(dependencies) == 5
    assert [item['module'] for item in dependencies] == plan['accepted_project_modules'] == [FOUNDATION, TRANSPORT, NINEFOURTH, FURTHER, FOURTHCHAIN]
""")
preflight = change(preflight, "'targets': TARGETS, 'endpoint_count': 4", "'targets': TARGETS, 'endpoint_count': 1")
(PACKET / 'preflight_inputs.py').write_text(preflight)
controller = change(controller, 'Two new direct Lean modules; the four accepted imports are never rebuilt or replayed.',
                    'One new direct Lean module; the five accepted imports are never rebuilt or replayed.')
controller = change(controller, "'accepted_import_count':4,'new_endpoint_count':4", "'accepted_import_count':5,'new_endpoint_count':1")
controller = change(controller, "receipt['new_compiles']==receipt['new_replays']==receipt['new_imported_audits']==2", "receipt['new_compiles']==receipt['new_replays']==receipt['new_imported_audits']==1")
controller = change(controller, 'TWO_MODULE_FOUR_ENDPOINTS_STRICT_PASS', 'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS')
controller = change(controller, 'r89-fourth-chain-evidence', 'r89-fifth-chain-evidence')
(PACKET / 'verify_fifth_chain.py').write_text(controller)
workflow = (OLD / 'workflow.yml.txt').read_text()
workflow = change(workflow, 'Strict Serotine89 correlated fourth columns', 'Strict Serotine89 correlated fifth columns')
workflow = workflow.replace('p196-r89-fourth-chain-strict', 'p196-r89-fifth-chain-strict')
workflow = workflow.replace('/fourth-chain-gate/', '/fifth-chain-gate/')
workflow = workflow.replace('verify_fourth_chain.py', 'verify_fifth_chain.py')
workflow = workflow.replace('r89-fourth-chain-evidence', 'r89-fifth-chain-evidence')
workflow = workflow.replace('r89-fourth-chain-strict', 'r89-fifth-chain-strict')
workflow = change(workflow,
    '            /research/checkpoints/serotine89-prefix10176/new7114-fourth-chain/\n            /research/checkpoints/serotine89-prefix10176/7114-fourth-ancestry/',
    '            /research/checkpoints/serotine89-prefix10176/7114-fifth-chain/')
workflow = change(workflow,
    '            /research/checkpoints/serotine89-prefix10176/accepted-51673662590/proof-evidence.zip',
    '            /research/checkpoints/serotine89-prefix10176/accepted-51673662590/proof-evidence.zip\n            /' + str(PORTABLE.relative_to(REPO)))
(PACKET / 'workflow.yml.txt').write_text(workflow)
print(json.dumps({'status': plan['status'], 'workflow_active': False, 'expected_modules': 1,
                  'expected_endpoints': 1, 'accepted_imports': 5, 'selected_original_members': 62,
                  'native_invocations': 0, 'plan_sha256': digest((PACKET / 'plan.json').read_bytes())}))
