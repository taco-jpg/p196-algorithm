#!/usr/bin/env python3
"""Prepare the finite two-module fourth-column gate without executing proofs."""
from pathlib import Path
import ast
import hashlib
import json
import shutil
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OLD = ROOT / 'further-growth-gate'
MODULES = [
    ('P196.Prefix10176.FourthChain7114', 'new7114-fourth-chain', 'FourthChain7114',
     ['physical_fourth_chain_correlations', 'canonical_orbit_fourth_chain_correlations'],
     ['P196.Prefix10176.FurtherGrowthBound']),
    ('P196.Prefix10176.GrowingPredecessorFourth', '7114-fourth-ancestry', 'GrowingPredecessorFourth',
     ['physical_growth_fourth_cases', 'physical_nongrowth_growth_fourth_cases'],
     ['P196.Prefix10171.Branch1279.PhysicalTransport']),
]

def replace_once(text, before, after):
    assert text.count(before) == 1, (before, text.count(before))
    return text.replace(before, after, 1)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

pre = (OLD / 'preflight_inputs.py').read_text()
pre = replace_once(pre, 'Exact three-import intake.', 'Exact four-import intake for two new modules.')
pre = replace_once(pre, "TARGET = 'P196.Prefix10176.FurtherGrowthBound'", "FURTHER = 'P196.Prefix10176.FurtherGrowthBound'")
pre = replace_once(pre, 'TARGETS = [TARGET]\n', '')
a = pre.index('PLAN_PATH =')
b = pre.index('def validate_lean', a)
pre = pre[:a] + '''PLAN_PATH = PACKET / 'plan.json'
INITIAL_PLAN = read(PLAN_PATH)
INITIAL_PLAN_SHA256 = sha(PLAN_PATH)
assert INITIAL_PLAN['expected_module_count'] == 2
assert INITIAL_PLAN['expected_endpoint_count'] == 4
assert INITIAL_PLAN['status'] in {'PENDING_FINAL_SOURCE_FREEZE', 'FROZEN_SOURCE_ONLY'}
TARGETS = [item['module'] for item in INITIAL_PLAN['modules']]
assert TARGETS == ['P196.Prefix10176.FourthChain7114', 'P196.Prefix10176.GrowingPredecessorFourth']
assert all(len(item['endpoints']) == len(set(item['endpoints'])) == 2 for item in INITIAL_PLAN['modules'])
assert all(re.fullmatch(re.escape(item['module']) + r'\\.[A-Za-z_][A-Za-z_0-9]*', n)
           for item in INITIAL_PLAN['modules'] for n in item['endpoints'])
ENDPOINTS = {item['module']: [n.removeprefix(item['module'] + '.') for n in item['endpoints']]
            for item in INITIAL_PLAN['modules']}
SOURCE_HASHES = {item['module']: item['source']['sha256'] for item in INITIAL_PLAN['modules']}

''' + pre[b:]
a = pre.index('def load_accepted_ninefourth')
b = pre.index('def preflight', a)
loader = pre[a:b]
further = loader.replace('load_accepted_ninefourth(nine, rules, original_intake, identity)',
                        'load_accepted_furthergrowth(nine, rules, original_intake, identity, nine_spec)')
further = further.replace('NINEFOURTH', 'FURTHER').replace('ninefourth_accepted', 'furthergrowth_accepted')
further = further.replace("'ONE_MODULE_THREE_ENDPOINTS_STRICT_PASS'", "'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS'")
further = further.replace("result['accepted_import_count'] == 2", "result['accepted_import_count'] == 3")
further = further.replace("result['new_endpoint_count'] == 3", "result['new_endpoint_count'] == 1")
further = further.replace("len(target['endpoints']) == 3", "len(target['endpoints']) == 1")
further = further.replace("== [TRANSPORT]", "== [NINEFOURTH, TRANSPORT]")
further = further.replace("rules.strip(audit), re.M)) == 3", "rules.strip(audit), re.M)) == 1")
further = further.replace("== {FOUNDATION, TRANSPORT}", "== {FOUNDATION, TRANSPORT, NINEFOURTH}")
further = further.replace("len(axioms) == 3", "len(axioms) == 1")
further = further.replace('three explicit imported expected-type examples.', 'one explicit imported expected-type example.')
anchor = "    assert [s['stage'] for s in target['stages']] == ['compile', 'replay', 'audit']"
extra = """    reused_nine = original_dependencies[NINEFOURTH]
    assert reused_nine['source_sha256'] == nine_spec['source_sha256']
    assert reused_nine['object_sha256'] == nine_spec['object_sha256']
    assert reused_nine['trace_sha256'] is None
"""
further = replace_once(further, anchor, extra + anchor)
pre = pre[:b] + further + pre[b:]
a = pre.index('    source = bound(REPO, plan[\'source\'])', pre.index('def preflight'))
b = pre.index('    blobs = load_selected(intake, archives)', a)
new_sources = '''    sources, audits, audit_hashes = {}, {}, {}
    assert plan['expected_module_count'] == 2 and plan['expected_endpoint_count'] == 4
    for item in plan['modules']:
        target = item['module']; names = item['endpoints']
        source = bound(REPO, item['source']); audit = bound(REPO, item['audit'])
        assert source.stat().st_size == item['source']['bytes']
        assert audit.stat().st_size == item['audit']['bytes']
        assert item['direct_imports'] == ([FURTHER] if target == TARGETS[0] else [TRANSPORT])
        source_clean = validate_lean(rules, source, item['direct_imports'])
        audit_clean = validate_lean(rules, audit, [target])
        source_prints = re.findall(r'^[ \\t]*#print axioms\\s+(\\S+)', source_clean, re.M)
        assert [n if n.startswith(target + '.') else target + '.' + n for n in source_prints] == names
        assert re.findall(r'^[ \\t]*#print axioms\\s+(\\S+)', audit_clean, re.M) == names
        checks = re.findall(r'^[ \\t]*#check\\s+@?(\\S+)', audit_clean, re.M)
        assert checks == [] or checks == names
        assert len(re.findall(r'^[ \\t]*example\\b', audit_clean, re.M)) == 2
        application = r':=\\s*(?:@\\s*|by\\s+exact\\s+@?)(' + re.escape(target) + r'\\.[A-Za-z_][A-Za-z_0-9]*)\\b'
        assert re.findall(application, audit_clean) == names
        sources[target], audits[target], audit_hashes[target] = source, audit, sha(audit)
'''
pre = pre[:a] + new_sources + pre[b:]
pre = replace_once(pre, '    assert len(blobs) == 34\n    destinations', '''    assert len(blobs) == 34
    further_path = bound(PACKET, plan['furthergrowth_intake']); further = read(further_path)
    further_blobs, further_archive, further_acceptance = load_accepted_furthergrowth(further, rules, intake, identity, nine)
    blobs.update(further_blobs); archives['furthergrowth_accepted'] = further_archive
    assert len(blobs) == 48
    destinations''')
pre = replace_once(pre, '    assert len(dependencies) == 3\n', '''    assert len(dependencies) == 3
    dependencies.append({'module': FURTHER,
                         'source_path': str(destinations[('furthergrowth_accepted', further['source_member'])]),
                         'source_sha256': further['source_sha256'],
                         'object_path': str(destinations[('furthergrowth_accepted', further['object_member'])]),
                         'object_sha256': further['object_sha256'], 'trace_path': None, 'trace_sha256': None,
                         'acceptance': further_acceptance})
    assert len(dependencies) == 4
''')
pre = replace_once(pre, '[*archives.values(), identity_path, rules_path, source, audit, intake_path]',
                   '[*archives.values(), identity_path, rules_path, *sources.values(), *audits.values(), intake_path]')
pre = replace_once(pre, "'sources': {TARGET: str(source)}, 'audit_path': str(audit), 'audit_sha256': sha(audit)",
                   "'sources': {m: str(p) for m, p in sources.items()}, 'audits': {m: str(p) for m, p in audits.items()}, 'audit_sha256': audit_hashes")
pre = replace_once(pre, "'targets': TARGETS, 'endpoint_count': 1", "'targets': TARGETS, 'endpoint_count': 4")
ast.parse(pre)
(HERE / 'preflight_inputs.py').write_text(pre)

controller = (OLD / 'verify_furthergrowth.py').read_text()
controller = controller.replace('One new direct Lean module; the three accepted imports', 'Two new direct Lean modules; the four accepted imports')
controller = replace_once(controller, "'accepted_import_count':3,'new_endpoint_count':1", "'accepted_import_count':4,'new_endpoint_count':4")
controller = replace_once(controller, "shutil.copyfile(inputs['audit_path'],audit);assert sha(audit)==inputs['audit_sha256']", "shutil.copyfile(inputs['audits'][m],audit);assert sha(audit)==inputs['audit_sha256'][m]")
controller = replace_once(controller, "receipt['new_imported_audits']==1", "receipt['new_imported_audits']==2")
controller = replace_once(controller, "'ONE_MODULE_ONE_ENDPOINT_STRICT_PASS'", "'TWO_MODULE_FOUR_ENDPOINTS_STRICT_PASS'")
controller = replace_once(controller, "'r89-furthergrowth-evidence'", "'r89-fourth-chain-evidence'")
ast.parse(controller)
(HERE / 'verify_fourth_chain.py').write_text(controller)

shutil.copyfile(OLD / 'ninefourth-intake.json', HERE / 'ninefourth-intake.json')
accepted = ROOT / 'accepted-51673662590'
with zipfile.ZipFile(accepted / 'proof-evidence.zip') as z:
    report = json.loads(z.read('result.json')); target, = report['targets']
    names = ['result.json', 'runtime.json', 'work/sources/P196/Prefix10176/FurtherGrowthBound.lean',
             'work/module-objects/P196/Prefix10176/FurtherGrowthBound.olean', 'work/audits/FurtherGrowthBoundAudit.lean']
    for phase in ['compile', 'replay', 'audit']:
        names.extend('01-FurtherGrowthBound/' + phase + suffix for suffix in ['.json', '.stdout.log', '.stderr.log'])
    further = {
        'status': 'ACCEPTED', 'module': 'P196.Prefix10176.FurtherGrowthBound',
        'archive': {'repository_path': 'research/checkpoints/serotine89-prefix10176/accepted-51673662590/proof-evidence.zip',
                    'bytes': (accepted/'proof-evidence.zip').stat().st_size, 'sha256': digest(accepted/'proof-evidence.zip')},
        'trace': None, 'accepted_key': None,
        'source_member': names[2], 'object_member': names[3], 'audit_member': names[4],
        'result_member': names[0], 'runtime_member': names[1], 'stage_prefix': '01-FurtherGrowthBound',
        'required_result_status': report['status'], 'source_sha256': target['source_sha256'],
        'object_sha256': target['object_sha256'], 'object_bytes': len(z.read(names[3])),
        'audit_sha256': hashlib.sha256(z.read(names[4])).hexdigest(), 'endpoints': target['endpoints'],
        'provenance': {'producing_commit': report['source_commit'], 'run_id': 51673662590, 'job_id': 159731910413, 'artifact_id': 17802294737},
        'members': {name: {'bytes': len(z.read(name)), 'sha256': hashlib.sha256(z.read(name)).hexdigest()} for name in names},
    }
(HERE / 'furthergrowth-intake.json').write_text(json.dumps(further, indent=2)+'\n')
old_plan = json.loads((OLD / 'plan.json').read_text())
plan = {'schema': 'p196-two-module-four-endpoint-fourth-chain-v1', 'status': 'PENDING_FINAL_SOURCE_FREEZE',
        'toolchain': 'leanprover/lean4:v4.19.0', 'expected_module_count': 2, 'expected_endpoint_count': 4,
        'dependency_intake': old_plan['dependency_intake'],
        'ninefourth_intake': {'path': 'ninefourth-intake.json', 'sha256': digest(HERE/'ninefourth-intake.json')},
        'furthergrowth_intake': {'path': 'furthergrowth-intake.json', 'sha256': digest(HERE/'furthergrowth-intake.json')},
        'accepted_project_modules': ['P196.Foundations.LychrelDigitSums', 'P196.Prefix10171.Branch1279.PhysicalTransport',
                                     'P196.Prefix10176.NineFourth', 'P196.Prefix10176.FurtherGrowthBound'], 'modules': []}
for mod, folder, stem, names, imports in MODULES:
    prefix = 'research/checkpoints/serotine89-prefix10176/' + folder + '/'
    plan['modules'].append({'module': mod, 'endpoints': [mod+'.'+name for name in names], 'direct_imports': imports,
                            'source': {'path': prefix+stem+'.lean.txt', 'sha256': None, 'bytes': None},
                            'audit': {'path': prefix+stem+'.expected-audit.lean.txt', 'sha256': None, 'bytes': None}})
(HERE / 'plan.json').write_text(json.dumps(plan, indent=2)+'\n')

workflow = (OLD/'workflow.yml.txt').read_text()
workflow = workflow.replace('name: Strict Serotine89 further-growth bound', 'name: Strict Serotine89 correlated fourth columns')
workflow = workflow.replace('furthergrowth', 'fourth-chain').replace('further-growth-gate', 'fourth-chain-gate')
workflow = workflow.replace('further growth', 'fourth chain').replace('FurtherGrowth', 'FourthChain')
workflow = workflow.replace('verify_fourth-chain.py', 'verify_fourth_chain.py')
start = workflow.index('          sparse-checkout: |\n')
end = workflow.index('      - name:', start)
checkout = '''          sparse-checkout: |
            /research/checkpoints/serotine89-prefix10176/new7114-fourth-chain/
            /research/checkpoints/serotine89-prefix10176/7114-fourth-ancestry/
            /research/checkpoints/serotine89-prefix10176/fourth-chain-gate/
            /research/checkpoints/serotine89-prefix10176/nine-fourth/dependency-intake.json
            /research/checkpoints/serotine89-prefix10176/accepted-51672763206/proof-evidence.zip
            /research/checkpoints/serotine89-prefix10176/accepted-51673662590/proof-evidence.zip
            /research/checkpoints/serotine89-prefix10171/branch1279/accepted/proof-evidence.zip
            /research/checkpoints/serotine69-twozero-20261224/accepted-inputs.tar.gz
            /research/checkpoints/serotine69-twozero-20261224/producing-checker-identity.json
            /research/checkpoints/serotine69-twozero-20261224/lean_source.py
            /.github/workflows/research-r89-fourth-chain-strict.yml
            /.gitignore
'''
workflow = workflow[:start] + checkout + workflow[end:]
(HERE/'workflow.yml.txt').write_text(workflow)
print(json.dumps({'status': 'UNFROZEN_SOURCE_ONLY_SCAFFOLD', 'files': [p.name for p in HERE.iterdir() if p.is_file()],
                  'new_scope': '2 modules/4 endpoints;4 unchanged accepted imports;6 new proof stages', 'native_executions': 0}))
