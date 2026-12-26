#!/usr/bin/env python3
"""Author-only literal derivation; never imports or executes a target program."""
from pathlib import Path
import hashlib
import json
import shutil

TASK_ROOT = Path('/tmp/p196_numeric_completeness_batch_41ada')
INPUT = TASK_ROOT / 'source_preparation_0001'
OUT = TASK_ROOT / 'inert_packet_0001'
OLD = 'profile_cut_chain/fixed_batch'
NEW = 'profile_numeric_certificate_chain/fixed_batch'
OLD_PREFIX = 'reproduction/actual196_finite_cut_chain_41ada/hosted_fixed_batch'
PREFIX = 'reproduction/actual196_numeric_certificate_chain_41ada/hosted_fixed_batch'
NAMES = ['ProfileCompactCertificateCompleteness', 'ProfileCheckedNumericCharacterization']
COUNTS = [3, 1]
NUMERIC = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'
NUMERIC_SHA = '396c21e61a45a61dd83653d2dac86168980e19267f67b09e250a467e86b42848'
NUMERIC_OBJECT = 'bd8bd67c01460d02da556ec74a62217d0aa3c2eb12c2f52b75d347c13bd3ed77'
STRICT_SHA = '95b82b2dacd6123ffc77dd24f7bc4a154f7dc5936cfa39132065140390a14b93'
COMPILE_SHA = 'ddd04bc65345db60bb2411666c61ca28d6cf597fbfe78695d8dcd27b7f7c10d3'
SOURCE_COMMITS = ['35ea42f36cb1d6513fc2926b0da76b51d0fab5a5', '9e8c5f519d06b31b433553d9dcf8b81b3063a5be']
REVIEW_COMMITS = ['17aa14f29354beeb2d7eb5a46396aebe9e68b47b', '204b6f97cde2d880a348c6cae7db9f8fd122e042']
DERIVATIONS = []

def sha(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {'sha256': sha(raw), 'bytes': len(raw), 'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')

def copy(src, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dest)

class Derivative:
    def __init__(self, parent, output):
        self.parent, self.output = parent, output
        self.original = (INPUT / 'parent' / parent).read_text()
        self.value = self.original
        self.edits = []

    def replace(self, old, new, count=None):
        assert old != new and old, (self.output, old)
        found = self.value.count(old)
        assert found > 0 and (count is None or found == count), (self.output, old, found, count)
        positions = []
        start = 0
        while True:
            at = self.value.find(old, start)
            if at < 0:
                break
            positions.append(at)
            start = at + len(old)
        before = self.value
        self.value = self.value.replace(old, new)
        self.edits.append({'old': old, 'new': new, 'count': found, 'positions': positions,
            'result_positions': [at + i * (len(new) - len(old)) for i, at in enumerate(positions)],
            'before_sha256': sha(before), 'after_sha256': sha(self.value)})
        return self

    def common(self):
        if OLD in self.value:
            self.replace(OLD, NEW)
        if OLD_PREFIX in self.value:
            self.replace(OLD_PREFIX, PREFIX)
        if 'p196-fixed-cut-chain' in self.value:
            self.replace('p196-fixed-cut-chain', 'p196-fixed-numeric-certificate-chain')
        if 'p196_fixed_cut_chain_binding' in self.value:
            self.replace('p196_fixed_cut_chain_binding', 'p196_fixed_numeric_certificate_chain_binding')
        if 'FIXED_CUT_CHAIN' in self.value:
            self.replace('FIXED_CUT_CHAIN', 'FIXED_NUMERIC_CERTIFICATE_CHAIN')
        if 'actual_loop_acceptance' in self.value:
            self.replace('actual_loop_acceptance', 'actual_numeric_acceptance')
        if 'original_independent_loop_acceptance' in self.value:
            self.replace('original_independent_loop_acceptance', 'original_independent_numeric_acceptance')
        return self

    def finish(self):
        inverse = self.value
        for e in reversed(self.edits):
            for at in reversed(e['result_positions']):
                assert inverse[at:at + len(e['new'])] == e['new']
                inverse = inverse[:at] + e['old'] + inverse[at + len(e['new']):]
        assert inverse == self.original
        dest = OUT / self.output
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(self.value)
        result = {'schema': 'p196-exact-source-literal-derivation-v1', 'parent_path': 'history/accepted_cut_chain/' + self.parent,
            'output_path': self.output, 'parent': identity(self.original), 'output': identity(self.value),
            'operations': self.edits, 'operation_count': len(self.edits), 'replacement_count': sum(e['count'] for e in self.edits),
            'exact_forward': True, 'exact_inverse': True, 'subject_executions': 0, 'ast_calls': 0}
        name = self.output.replace('/', '__') + '.json'
        dump(OUT / 'derivations' / name, result)
        DERIVATIONS.append(result)
        return self.value

assert not OUT.exists(), 'Fresh inert source derivation directory required'
OUT.mkdir(parents=True)
for path in (INPUT / 'parent').iterdir():
    if path.is_file():
        copy(path, OUT / 'history/accepted_cut_chain' / path.name)
for name in ['known_85_import_inventory.json', 'known_1811_execution_inputs.json', 'known_1811_requirements.json', 'numeric_original_strict_acceptance.json', 'numeric_original_compile_receipt.json']:
    copy(INPUT / 'reference' / name, OUT / 'reference' / name)
copy(INPUT / 'replay_owned_module.py', OUT / 'replay_owned_module.py')
for name, expected in [('download_bootstrap_artifacts.py', '849c5af056ea3109434e10fc860ef4ce307191a27b0fc57034136f3a75a3955a'), ('restore_runtime_portable.py', '2f981499b888b7aa2e7ba33260f1bd1dc626c5e4688132e196874bc72ee4377b')]:
    source = Path('/tmp/p196_numeric_hosted_peer_64246010/helpers') / name
    assert sha(source.read_bytes()) == expected
    copy(source, OUT / 'helpers' / name)
requirements_source = Path('/tmp/p196_numeric_hosted_peer_64246010/requirements.json')
assert sha(requirements_source.read_bytes()) == 'df5e935d9d740e372632fbaf654363e4a101df366c8df115a8ae326e2e60773a'
copy(requirements_source, OUT / 'reference/known_2340_official_requirements.json')
req = json.loads(requirements_source.read_bytes())
assert req['required_paths'] == len(req['destinations']) == 2340 and len(req['contents']) == 1372
known_inputs = {'schema': 'p196-numeric-reviewed-predecessor-restoration-inputs-v1',
    'status': 'SOURCE_ONLY_PREDECESSOR_REQUIREMENTS_SNAPSHOT_NOT_FULL_ACCEPTANCE',
    'source_commit': '6424601022b760d1a406fd4641eaba861b7ff8e4',
    'requirements_sha256': sha(requirements_source.read_bytes()),
    'required_paths': 2340,
    'protected_files': [{k: row[k] for k in ['path', 'sha256', 'bytes']} for row in req['destinations']],
    'numeric_full_acceptance': None, 'subject_executions': 0}
dump(OUT / 'reference/known_2340_official_execution_inputs.json', known_inputs)
strict = json.loads((INPUT / 'reference/numeric_original_strict_acceptance.json').read_text())
assert sha((INPUT / 'reference/numeric_original_strict_acceptance.json').read_bytes()) == STRICT_SHA
numeric_endpoints = [row['endpoint'] for row in strict['endpoint_compiler_evidence']]
assert len(numeric_endpoints) == 6

old_names = "('ProfileCutExactness', 'ProfileFiniteCutClause', 'ProfileCutSeparator')"
new_names = repr(tuple(NAMES))
guard = Derivative('batch_binding.py', 'batch_binding.py').common()
guard.replace('Bindings for the fixed CutExactness / FiniteCutClause / Separator proof chain.', 'Bindings for the fixed CertificateCompleteness / CheckedNumericCharacterization proof chain.', 1)
guard.replace(old_names, new_names, 1).replace('COUNTS = (4, 3, 4)', 'COUNTS = (3, 1)', 1)
old_constants = "LOOP = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut'\nLOOP_SOURCE_SHA = '1767052ae9ce89aff2455ccf0497bbbc27c08650adda9a09bafcc9bb114bf69f'\nLOOP_ENDPOINT = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.ReachDepth.LoopCut.reachable_cut_seed_or_incoming'"
new_constants = "NUMERIC = " + repr(NUMERIC) + "\nNUMERIC_SOURCE_SHA = " + repr(NUMERIC_SHA) + "\nNUMERIC_OBJECT_SHA = " + repr(NUMERIC_OBJECT) + "\nNUMERIC_COMPILE_SHA = " + repr(COMPILE_SHA) + "\nNUMERIC_STRICT_ACCEPTANCE_SHA = " + repr(STRICT_SHA) + "\nNUMERIC_ENDPOINTS = " + repr(numeric_endpoints)
guard.replace(old_constants, new_constants, 1)
for old, new in [('LOOP_CUT', 'NUMERIC_CLAUSE'), ('LOOP_SOURCE_SHA', 'NUMERIC_SOURCE_SHA'), ('[LOOP_ENDPOINT]', 'NUMERIC_ENDPOINTS'), ('LOOP', 'NUMERIC'), ('LoopCut', 'NumericClause'), ('known_80_import_inventory', 'known_85_import_inventory'), ('known_80_inventory_sha256', 'known_85_inventory_sha256'), ('known_1040_execution_inputs', 'known_2340_official_execution_inputs'), ('known_1040_inputs_sha256', 'known_2340_inputs_sha256'), ('0 <= index < 3', '0 <= index < 2'), ('Only the three fixed stages', 'Only the two fixed stages'), ('Only the three independently authorized new modules', 'Only the two independently authorized new modules'), ('Exactly eleven fresh endpoint audits', 'Exactly four fresh endpoint audits'), ("len(plan['stages']) == 3", "len(plan['stages']) == 2"), ("stage['accepted_dependency_count'] == 81 + i", "stage['accepted_dependency_count'] == 86 + i"), ("stage['closure_count'] == 82 + i", "stage['closure_count'] == 87 + i"), ("binding['accepted_dependency_count'] == 81", "binding['accepted_dependency_count'] == 86"), ("len(known['modules']) == len(old) == 80", "len(known['modules']) == len(old) == 85"), ('Exact retained accepted eighty', 'Exact retained accepted eighty-five'), ("primary['fresh_endpoint_audits'] == 1", "primary['fresh_endpoint_audits'] == 6"), ('one-module one-endpoint acceptance', 'one-module six-endpoint acceptance'), ('exact accepted eighty', 'exact accepted eighty-five'), ("NUMERIC_SOURCE_SHA, 3167", "NUMERIC_SOURCE_SHA, 12883"), ("inputs['dependency_count'] == 81", "inputs['dependency_count'] == 86"), ("inventory['accepted_dependency_modules'] == len(inventory['modules']) == 81", "inventory['accepted_dependency_modules'] == len(inventory['modules']) == 86"), ('Exactly eighty accepted dependencies plus NumericClause', 'Exactly eighty-five accepted dependencies plus NumericClause'), ("len(inherited['protected_files']) == 1040", "len(inherited['protected_files']) == 2340"), ('len(known) == 81 and NUMERIC in known', 'len(known) == 86 and NUMERIC in known'), ('len(closure) == 82 + i', 'len(closure) == 87 + i')]:
    guard.replace(old, new)
guard.replace("type(primary['incomplete_modules']) is int and primary['incomplete_modules'] == 0", "((type(primary['incomplete_modules']) is int and primary['incomplete_modules'] == 0) or (type(primary['incomplete_modules']) is list and primary['incomplete_modules'] == []))", 1)
guard.replace("target['module'] == NUMERIC and target['source_sha256'] == NUMERIC_SOURCE_SHA,", "target['module'] == NUMERIC and target['source_sha256'] == NUMERIC_SOURCE_SHA and\n         target['object_sha256'] == NUMERIC_OBJECT_SHA and target['object_bytes'] == 391976 and\n         target['compile_receipt_sha256'] == NUMERIC_COMPILE_SHA,", 1)
guard.replace("    root_review_path = role_bytes(binding, 'independent_review')", "    strict_path = role_bytes(binding, 'strict_acceptance')\n    need(sha(strict_path) == NUMERIC_STRICT_ACCEPTANCE_SHA, 'Exact prior original strict acceptance')\n    strict = read(strict_path)\n    need(strict['status'] == 'ROOT_ACCEPTED_ORIGINAL_STRICT_COMPILATION_OFFICIAL_PENDING' and\n         strict['source']['sha256'] == NUMERIC_SOURCE_SHA and strict['source']['bytes'] == 12883 and\n         strict['object']['sha256'] == NUMERIC_OBJECT_SHA and strict['object']['bytes'] == 391976 and\n         strict['compile_receipt']['sha256'] == NUMERIC_COMPILE_SHA,\n         'Full acceptance must retain the genuine originally compiled Numeric source and object')\n    root_review_path = role_bytes(binding, 'independent_review')", 1)
guard.replace("    exact({m:p for m,p in accepted.items() if m != NUMERIC}, inherited_eighty,\n          'Unchanged original eighty-module source-scope derivation')", "    need(len(inherited_eighty) == 80 and set(inherited_eighty) <= set(accepted),\n         'Unchanged original eighty-module source-scope derivation')\n    for module, pins in inherited_eighty.items():\n        exact(accepted[module], pins, 'Every ancestral source/object identity remains exact')\n    expected_additions = {'P196.FoldedDFAMonitor.AnchoredReachableOrder.' + name for name in\n        ('ProfileReachLoopCut', 'ProfileCutExactness', 'ProfileFiniteCutClause',\n         'ProfileCutSeparator', 'ProfileCompactTransitionSeparator', 'ProfileCompactNumericClause')}\n    exact(set(accepted) - set(inherited_eighty), expected_additions,\n          'Exactly the six original accepted extensions beyond the ancestral eighty')", 1)
# canonical() only accepts JSON types; compare these exact sets as sorted arrays.
guard.replace("exact(set(accepted) - set(inherited_eighty), expected_additions,", "exact(sorted(set(accepted) - set(inherited_eighty)), sorted(expected_additions),", 1)
guard.finish()

coordinator = Derivative('run_fixed_batch.py.template', 'templates/run_fixed_batch.py.template').common()
coordinator.replace('Exactly three new original cut-chain stages', 'Exactly two new original numeric-certificate stages', 1)
coordinator.replace(old_names, new_names, 1).replace('COUNTS = (4, 3, 4)', 'COUNTS = (3, 1)', 1)
for old, new in [('LOOP_CUT', 'NUMERIC_CLAUSE'), ('LoopCut', 'NumericClause'), ("plan['module_count'] == 3 and plan['endpoint_count'] == 11", "plan['module_count'] == 2 and plan['endpoint_count'] == 4"), ('three-module eleven-endpoint chain', 'two-module four-endpoint chain'), ('FIRST_FIXED_THREE_STAGE_STRICT_BATCH', 'FIRST_FIXED_TWO_STAGE_STRICT_BATCH'), ("restored['source_object_import_pairs'] == 81", "restored['source_object_import_pairs'] == 86"), ('len(known) == 81', 'len(known) == 86'), ('range(3)', 'range(2)'), ('len(previous) == 3', 'len(previous) == 2'), ("sum(c['fresh_endpoint_audits'] for c in previous) == 11", "sum(c['fresh_endpoint_audits'] for c in previous) == 4"), ("state['compile_helper_invocations'] == state['official_helper_invocations'] == 3", "state['compile_helper_invocations'] == state['official_helper_invocations'] == 2"), ('original three-stage execution', 'original two-stage execution'), ('ALL_THREE', 'ALL_TWO'), ("'module_count': 3, 'strict_compiles': 3, 'same_object_official_replays': 3", "'module_count': 2, 'strict_compiles': 2, 'same_object_official_replays': 2"), ("'fresh_endpoint_audits': 11", "'fresh_endpoint_audits': 4")]:
    coordinator.replace(old, new)
coordinator.finish()

restorer = Derivative('restore_inputs.py.template', 'templates/restore_inputs.py.template').common()
restorer.replace("'source_object_import_pairs': 81", "'source_object_import_pairs': 86", 1)
restorer.replace("requirements['accepted_dependencies'] == 81 and requirements['target_closure'] == 82", "requirements['accepted_dependencies'] == 86 and requirements['target_closure'] == 87", 1)
restorer.finish()

printer = Derivative('print_retained_diagnostics.py', 'print_retained_diagnostics.py').common()
printer.replace(old_names, new_names, 1)
printer.replace('/tmp/p196_profile_cut_chain_', '/tmp/p196_profile_numeric_certificate_chain_', 1)
printer.finish()

workflow = Derivative('workflow.yml.draft', 'workflow.yml.draft').common()
workflow.replace('First fixed P196 cut-chain strict verification', 'First fixed P196 numeric certificate chain verification', 1)
workflow.replace('41ada-finite-cut-chain-first-batch', '41ada-numeric-certificate-chain-first-batch')
workflow.replace('actual196_finite_cut_chain_41ada', 'actual196_numeric_certificate_chain_41ada')
workflow.replace('verify the three new stages', 'verify the two new stages', 1)
workflow.replace('p196-finite-cut-chain-first-batch-', 'p196-numeric-certificate-chain-first-batch-', 1)
workflow.replace('            /tmp/p196_profile_cut_chain_00_ProfileCutExactness\n            /tmp/p196_profile_cut_chain_01_ProfileFiniteCutClause\n            /tmp/p196_profile_cut_chain_02_ProfileCutSeparator\n', '            /tmp/p196_profile_numeric_certificate_chain_00_ProfileCompactCertificateCompleteness\n            /tmp/p196_profile_numeric_certificate_chain_01_ProfileCheckedNumericCharacterization\n', 1)
workflow.finish()

stages = []
old_ns = 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness'
old_ns_suffix = old_ns.removeprefix('Agent104.DFASafety.')
for i, (name, count, tag) in enumerate(zip(NAMES, COUNTS, ['completeness', 'checked'])):
    source = INPUT / 'sources' / (name + '.lean')
    source_raw = source.read_bytes()
    endpoint = json.loads((INPUT / 'sources' / (tag + '_endpoint_plan.json')).read_text())
    review = json.loads((INPUT / 'source_reviews' / (tag + '.json')).read_text())
    ns = endpoint['namespace']
    endpoints = [e.rsplit('.', 1)[-1] if isinstance(e, str) else e['name'] for e in endpoint['endpoints']]
    assert len(endpoints) == count and endpoint['source_sha256'] == sha(source_raw) == review['source_sha256']
    copy(source, OUT / 'sources' / (name + '.lean.txt'))
    copy(INPUT / 'sources' / (tag + '_endpoint_plan.json'), OUT / 'history/source_contracts' / (tag + '_endpoint_plan.json'))
    copy(INPUT / 'sources' / (tag + '_semantic_contract.json'), OUT / 'history/source_contracts' / (tag + '_semantic_contract.json'))
    copy(INPUT / 'source_reviews' / (tag + '.json'), OUT / 'reviews' / (name + '_source_API.json'))
    stage_path = NEW + '/stages/' + str(i).zfill(2) + '_' + name
    staging_path = '/tmp/p196_profile_numeric_certificate_chain_' + str(i).zfill(2) + '_' + name
    comp = Derivative('compile_new_module.py.template', 'templates/' + name + '/compile_new_module.py.template')
    comp.replace('/tmp/p196_profile_cut_chain_00_ProfileCutExactness', staging_path, 1)
    comp.replace(OLD + '/stages/00_ProfileCutExactness', stage_path, 2)
    comp.replace('P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCutExactness', 'P196.FoldedDFAMonitor.AnchoredReachableOrder.' + name, 1)
    comp.replace('extra["dependency_count"]!=81 or extra["complete_closure_count"]!=82', 'extra["dependency_count"]!=' + str(86 + i) + ' or extra["complete_closure_count"]!=' + str(87 + i), 1)
    comp.finish()
    official = Derivative('run_first_replay.py.template', 'templates/' + name + '/run_first_replay.py.template').common()
    official.replace(NEW + '/stages/00_ProfileCutExactness', stage_path, 1)
    official.replace('ProfileCutExactness', name)
    official.replace("'" + old_ns + "'", repr(ns), 1)
    official.replace("'" + old_ns_suffix + "'", repr(ns.removeprefix('Agent104.DFASafety.')), 1)
    official.replace('d2f0a03fe019d77cd75ee03a3474f3b315ddf958e83ee4d7661ab632bcba357b', sha(source_raw), 1)
    official.replace("['endpoint_count'] == 4", "['endpoint_count'] == " + str(count), 3)
    official.replace("inventory['prospective_total_module_closure'] == 82", "inventory['prospective_total_module_closure'] == " + str(87 + i), 1)
    official.replace("inventory['accepted_dependency_modules'] == 81", "inventory['accepted_dependency_modules'] == " + str(86 + i), 1)
    official.replace('len(inherited) == 81 and inherited == plan', 'len(inherited) == ' + str(86 + i) + ' and inherited == plan', 1)
    official.replace('len(protected_files) == 162', 'len(protected_files) == ' + str(2 * (86 + i)), 1)
    if i != 0:
        official.replace('extend_original_scope(inherited, 0)', 'extend_original_scope(inherited, ' + str(i) + ')', 1)
        official.replace('require_official_authorization(0, plan,', 'require_official_authorization(' + str(i) + ', plan,', 1)
        official.replace('p196-fixed-numeric-certificate-chain-0-first-replay', 'p196-fixed-numeric-certificate-chain-' + str(i) + '-first-replay', 1)
    official.finish()
    review_path = 'reviews/' + name + '_source_API.json'
    stages.append({'index': i, 'name': name, 'module': 'P196.FoldedDFAMonitor.AnchoredReachableOrder.' + name,
        'namespace': ns, 'endpoints': endpoints, 'endpoint_count': count, 'source_sha256': sha(source_raw),
        'source_bytes': len(source_raw), 'source_git_blob': identity(source_raw)['git_blob'], 'source_commit': SOURCE_COMMITS[i],
        'direct_p196_imports': [NUMERIC if i == 0 else 'P196.FoldedDFAMonitor.AnchoredReachableOrder.' + NAMES[0]],
        'stage_directory': stage_path, 'staging_directory': staging_path, 'accepted_dependency_count': 86 + i,
        'closure_count': 87 + i, 'actual_compile_receipt': None, 'actual_object': None, 'actual_official_receipt': None,
        'actual_invocation': None, 'actual_stage_verification': None,
        'compile_template_sha256': sha((OUT / comp.output).read_bytes()), 'official_template_sha256': sha((OUT / official.output).read_bytes()),
        'source_review': {'path': review_path, **identity((OUT / review_path).read_bytes()), 'status': review['status'], 'review_commit': REVIEW_COMMITS[i]}})

renderer = Derivative('render_bound_batch.js', 'binding/render_bound_batch.js').common()
renderer.replace('renderFixedCutBatch', 'renderFixedNumericCertificateBatch', 1)
for old, new in [('LOOP_CUT', 'NUMERIC_CLAUSE'), ('ProfileReachLoopCut', 'ProfileCompactNumericClause'), ('LoopCut', 'NumericClause'), ('1767052ae9ce89aff2455ccf0497bbbc27c08650adda9a09bafcc9bb114bf69f', NUMERIC_SHA), ('known_80_import_inventory', 'known_85_import_inventory'), ('known_1040_execution_inputs', 'known_2340_official_execution_inputs'), ('known_1040_requirements', 'known_2340_official_requirements'), ('original.module_count===3 && original.endpoint_count===11', 'original.module_count===2 && original.endpoint_count===4'), ('known.modules.length===80 && Object.keys(eighty).length===80', 'known.modules.length===85 && Object.keys(eighty).length===85'), ('Exact existing accepted eighty', 'Exact existing accepted eighty-five'), ('primary.fresh_endpoint_audits===1', 'primary.fresh_endpoint_audits===6'), ('full original one-endpoint acceptance', 'full original six-endpoint acceptance'), ('invocation.fresh_endpoint_audits===1', 'invocation.fresh_endpoint_audits===6'), ('binding.accepted_dependency_count===81', 'binding.accepted_dependency_count===86'), ('inventory.accepted_dependency_modules===81 && inventory.modules.length===81', 'inventory.accepted_dependency_modules===86 && inventory.modules.length===86'), ('Actual eighty-one original accepted source/object pairs', 'Actual eighty-six original accepted source/object pairs'), ('inputs.dependency_count===81', 'inputs.dependency_count===86'), ('inputs.complete_closure_count===82', 'inputs.complete_closure_count===87'), ('prior.protected_files.length===1040', 'prior.protected_files.length===2340'), ('requirements.accepted_dependencies===81', 'requirements.accepted_dependencies===86'), ('requirements.target_closure===82', 'requirements.target_closure===87'), ('c73941d1fb4abfaf0d672c41c34a6a82a98fccf789a2fb15541a0ab33edae352', sha(requirements_source.read_bytes())), ('base_dependencies:81,stage_closures:[82,83,84]', 'base_dependencies:86,stage_closures:[87,88]'), ('actual_new_stage_objects:[null,null,null]', 'actual_new_stage_objects:[null,null]'), ('actual_new_stage_receipts:[null,null,null]', 'actual_new_stage_receipts:[null,null]')]:
    renderer.replace(old, new)
renderer.replace('primary.incomplete_modules===0', '(primary.incomplete_modules===0 || (Array.isArray(primary.incomplete_modules) && primary.incomplete_modules.length===0))', 1)
renderer.replace('target.object_bytes>=64,"Original accepted NumericClause source/object"', 'target.object_bytes===391976 && target.object_sha256==="' + NUMERIC_OBJECT + '" &&\n       target.compile_receipt_sha256==="' + COMPILE_SHA + '","Original accepted NumericClause source/object"', 1)
renderer.replace('invocation=parse("invocation"), review=parse("independent_review"),', 'invocation=parse("invocation"), review=parse("independent_review"), strict=parse("strict_acceptance"),', 1)
renderer.replace('  const compiler="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023";', '  need(hash(actual.strict_acceptance)==="' + STRICT_SHA + '" &&\n       strict.status==="ROOT_ACCEPTED_ORIGINAL_STRICT_COMPILATION_OFFICIAL_PENDING" &&\n       strict.source.sha256===loopSource && strict.source.bytes===12883 &&\n       strict.object.sha256===target.object_sha256 && strict.object.bytes===target.object_bytes &&\n       strict.compile_receipt.sha256===hash(actual.compile),"Original accepted strict bytes retained");\n  const compiler="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023";', 1)
renderer.replace('["primary","compile","official","invocation","independent_review"]', '["primary","compile","official","invocation","independent_review","strict_acceptance"]', 1)
renderer.finish()

contract = json.loads((INPUT / 'parent/binding_contract.unbound.json').read_text())
contract.update(schema='p196-fixed-numeric-certificate-chain-original-dependency-binding-contract-v1', predecessor=NUMERIC,
    required_source_sha256=NUMERIC_SHA, actual_full_primary=None, actual_original_official_receipt=None,
    actual_original_invocation=None, actual_root_independent_acceptance=None, actual_base_protection_map=None,
    known_original_strict_source=dict(strict['source']), known_original_strict_object=dict(strict['object']),
    known_original_strict_acceptance_sha256=STRICT_SHA, stage_future_objects=[None,None], stage_future_receipts=[None,None],
    fixed_stage_counts={'modules':2,'endpoints':4,'imports':[86,87],'closures':[87,88]},
    root_authorization_status='PASS_FIXED_NUMERIC_CERTIFICATE_CHAIN_SOURCE_AND_EXECUTION_BOUNDARY',
    exact_original_2340_prepared_restoration_inputs_preserved=True,
    no_compiled_only_numeric_base=True,
    primary_incomplete_modules_allowed_representations=['integer_zero','empty_array'],
    actual_primary_schema=None, final_populated_data_review_required=True)
contract.pop('exact_original_1040_inputs_preserved')
contract['required_original_roles'].append('strict_acceptance')
contract['required_renderer_inputs'].append('strict_acceptance')
dump(OUT/'binding_contract.unbound.json',contract)
dump(OUT/'binding/actual_inputs.unbound.json', {'schema':'p196-numeric-certificate-chain-actual-input-slots-v1','status':'UNBOUND_NO_RENDERER_EXECUTION','primary':None,'official':None,'invocation':None,'independent_review':None,'root_acceptance_commit':None,'original_result_commit':None,'base_binding':None,'base_import_inventory':None,'base_execution_inputs':None,'requirements':None,'compiler_calls':0,'checker_calls':0,'renderer_calls':0})

parent_plan=json.loads((INPUT/'parent/plan.unbound.json').read_text())
plan={k:v for k,v in parent_plan.items() if k not in ['frozen_source_files','stages','known_80_inventory_sha256','known_1040_inputs_sha256','actual_loop_acceptance']}
plan.update(schema='p196-fixed-numeric-certificate-chain-first-batch-plan-v1',status='INERT_PENDING_GENUINE_NUMERIC_CLAUSE_ACCEPTANCE',
    package=PREFIX,branch='research/41ada-numeric-certificate-chain-first-batch',workflow_path='.github/workflows/research-41ada-numeric-certificate-chain-first-batch.yml',
    module_count=2,endpoint_count=4,stages=stages,known_accepted_dependency_count=85,required_actual_base_dependency_count=86,
    known_85_inventory_sha256=sha((OUT/'reference/known_85_import_inventory.json').read_bytes()),
    known_2340_inputs_sha256=sha((OUT/'reference/known_2340_official_execution_inputs.json').read_bytes()),
    original_requirements_sha256=sha((OUT/'reference/known_2340_official_requirements.json').read_bytes()),
    actual_numeric_acceptance=None,audit_endpoint_counts=[3,1],base_binding_sha256=None,base_inventory_sha256=None,
    base_execution_inputs_sha256=None,requirements_sha256=None,restorer_sha256=None,base_protected_paths=None,base_distinct_payloads=None,
    binding_guard_sha256=sha((OUT/'batch_binding.py').read_bytes()),workflow_sha256=sha((OUT/'workflow.yml.draft').read_bytes()),
    coordinator_template_sha256=sha((OUT/'templates/run_fixed_batch.py.template').read_bytes()),
    restorer_template_sha256=sha((OUT/'templates/restore_inputs.py.template').read_bytes()),
    renderer_sha256=sha((OUT/'binding/render_bound_batch.js').read_bytes()),diagnostic_sha256=sha((OUT/'print_retained_diagnostics.py').read_bytes()),
    predecessor_strict_acceptance_sha256=STRICT_SHA,predecessor_full_acceptance_pending=True,
    exact_numeric_first_failure_history_inherited=True,actual_primary_schema=None)
dump(OUT/'source_preparation.json', {'schema':'p196-fixed-numeric-certificate-chain-inert-source-preparation-v1','status':'SOURCE_ONLY_PENDING_NUMERIC_FULL_AND_INDEPENDENT_OPERATIONS_REVIEW','fixed_modules':NAMES,'endpoint_counts':COUNTS,'parent_source_commit':'b5d410e3f6b014dcaaeaf7d25389eac22f2cd41a','parent_source_prefix':OLD_PREFIX,'parent_full_acceptance_commit':'c22ac98800d395541f7dc625d08ea03a31c7f99f','new_module_count':2,'new_endpoint_count':4,'known_accepted_dependencies':85,'prospective_base_dependencies':86,'stage_imports':[86,87],'stage_closures':[87,88],'future_numeric_full_acceptance':None,'new_runtime_calls':0,'subject_calls':0,'ast_calls':0,'renderer_calls':0,'compiler_calls':0,'checker_calls':0,'old_proof_replays':0,'native_queries':0,'activation_calls':0,'no_successful_stage_repeat':True,'generated_stage_records_are_independent_reviews':False,'derivations':[{'output_path':r['output_path'],'operation_count':r['operation_count'],'replacement_count':r['replacement_count'],'exact_inverse':True} for r in DERIVATIONS]})
copy(Path(__file__),OUT/'authoring/derive_inert_source_0001.py')
dump(OUT/'review_request.json', {'schema':'p196-fixed-numeric-certificate-chain-inert-review-request-v1','requested_status':'PASS_FIXED_NUMERIC_CERTIFICATE_CHAIN_INERT_ORCHESTRATION_SOURCE','fixed_modules':NAMES,'endpoint_counts':COUNTS,'required_fields':['status','plan_sha256','source_manifest_sha256','binding_guard_sha256','renderer_sha256','coordinator_template_sha256','restorer_template_sha256','workflow_sha256','diagnostic_sha256','helper_sha256','fixed_modules','endpoint_counts','stage_import_counts','stage_closure_counts','numeric_full_acceptance_bound','runtime_actual_binding_authorized','subject_calls','ast_calls','proof_calls','old_proof_replays','activation_calls'],'review_scope':['Exact original source derivations and inverse reconstruction; untouched helper functions.','Only two new modules in topological order; stage 2 imports stage 1 only after genuine compile, same-object replay and all three imported audits.','Exact 85 accepted common imports, pending Numeric as 86th, strict original object pinned but never used as full acceptance.','All original 2340 prepared restoration destinations and 1372 immutable payload locators retained; original strict and official protection unions required after genuine full evidence.','All future dependency/full-result and new-stage object/receipt fields remain null. No runtime-derived record may claim to be independent acceptance.','60 s / 8 GiB / j1 / stack 262144 strict compilation; 1200 s / 8 GiB same-object replay and imported audits.','42 fixed bounded stdout roles and complete always-retained artifact; no old proof repetition or automatic retry.'],'execution_authorized':False,'source_api_reviews_must_not_be_repeated':True,'actual_base_data_review_required':True,'root_final_populated_execution_review_required':True})
readme='''# Numeric certificate chain: inert first-verification source\n\nThis separate fixed batch contains only ProfileCompactCertificateCompleteness (three endpoints) followed by ProfileCheckedNumericCharacterization (one endpoint). Both mathematical source/API reviews are retained unchanged. Numeric full acceptance remains an explicit unresolved prerequisite.\n\nThe original Numeric strict source and object are already genuine. They do not satisfy the full dependency gate. Before rendering, the actual six-endpoint Numeric primary, original official receipt/invocation/log/query, original compile, immutable carriers, and Root independent acceptance must be bound and reviewed. All 2,340 predecessor prepared restoration destinations and their 1,372 payload locators remain immutable, in addition to the actual original compile/official protection maps.\n\nThe accepted Cut-chain coordinator, strict single-module helpers, official wrapper and byte-restoration machinery are derived by recorded exact literal changes. The existing eighty-module source-scope derivation remains unchanged; the binding guard checks its precise subset and the six accepted extensions into the complete 86-module base. Current stage closures are 87 and 88.\n\nAfter Root approves the final fixed contract, a fresh runtime is restored once. Each source is installed only after its prerequisites are genuinely verified. The first stage receives one strict compile, one same-object replay and three fresh imported audits. Only its actual successful receipts and unchanged object can authorize the second stage. The second stage receives one strict compile, one same-object replay and one fresh imported audit. Runtime-generated binding records remain explicitly non-independent. Any failure stops before the later stage; no successful stage is repeated.\n\nThe inert package contains no executable bound plan, no source/run/job identity, no future object or receipt, no proof acceptance, and no activation. The original fixed 3/11, sibling 2/5, Compact, Family, Localized and Numeric proof histories are not repeated. No numeric emitter, solver query, CNF equivalence, invariant existence or resolution of P196 is asserted.\n'''
(OUT/'README.md').write_text(readme)
plan['frozen_source_files']=[{'path':str(p.relative_to(OUT)),**identity(p.read_bytes())} for p in sorted(OUT.rglob('*')) if p.is_file()]
dump(OUT/'plan.unbound.json',plan)
manifest={'schema':'p196-fixed-numeric-certificate-chain-source-manifest-v1','status':'INERT_PENDING_ACTUAL_NUMERIC_FULL_ACCEPTANCE_AND_INDEPENDENT_REVIEW','files':[{'path':str(p.relative_to(OUT)),**identity(p.read_bytes())} for p in sorted(OUT.rglob('*')) if p.is_file()]}
dump(OUT/'source_manifest.json',manifest)
print(json.dumps({'status':'INERT_SOURCE_WRITTEN','files':len(manifest['files'])+1,'derivations':len(DERIVATIONS),'operations':sum(r['operation_count'] for r in DERIVATIONS),'substitutions':sum(r['replacement_count'] for r in DERIVATIONS),'plan':identity((OUT/'plan.unbound.json').read_bytes()),'manifest':identity((OUT/'source_manifest.json').read_bytes()),'subject_calls':0,'renderer_calls':0}))
