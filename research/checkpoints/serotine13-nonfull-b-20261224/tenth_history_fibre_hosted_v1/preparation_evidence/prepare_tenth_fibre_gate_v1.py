#!/usr/bin/env python3
"""Prepare a held four-module gate; never start a native proof process."""
from pathlib import Path
from collections import Counter
from datetime import datetime, timezone
import ast
import copy
import hashlib
import json
import re
import shutil
import zipfile

ROOT = Path('/workspace/scratch/4b38b451f007')
BASE = ROOT / 'nonfull_b_history_hosted_continuation_v2'
HISTORY = Path('/tmp/p196-r13-history-success51662260442')
BNINE = ROOT / 'nonfull_b_nine_control_run51659490376'
DEST = ROOT / 'nonfull_b_tenth_fibre_hosted_v1'
CI = ROOT / 'nonfull_b_tenth_fibre_ci_v1'
NAMES = ['BDeltaOneTenthProfiles', 'BDeltaOneTenthClock',
         'BTenthFibreCore', 'BTenthFibreActual']
HASHES = [
    '27f9c5c49452756942a8f4db91388e9a55dafabf2a309604894df0efdf9b65b3',
    '760870b74512fd3621897328b3a848f2e223e2f586757a11c2892edab548680c',
    '9f15d1be13688341c370bc1f4644a2c766207759112d73cd23e5b4c5d0e102eb',
    'fa4a4a4b6d7010dc55d97d64336ad99f2045eaed28db901bc5256216b249f78e']


def sha(data):
    return hashlib.sha256(data).hexdigest()


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data if isinstance(data, bytes) else data.encode())


def write_json(path, value):
    save(path, json.dumps(value, indent=2, sort_keys=True) + '\n')


def imports(source):
    return re.findall(r'^import\s+(\S+)', source, re.M)


def replace_once(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new)


assert not DEST.exists() and not CI.exists(), 'preserve any earlier preparation'
DEST.mkdir()
CI.mkdir()
p = json.loads((BASE / 'pins.json').read_text())
actual_history_pins = json.loads((HISTORY / 'evidence/pins.json').read_text())
assert p['dependencies'] == actual_history_pins['dependencies']
assert p['accepted_research_modules'] == actual_history_pins['accepted_research_modules']

for row in p['accepted_research_modules']:
    data = (BASE / row['source_file']).read_bytes()
    assert sha(data) == row['source_sha256'] and len(data) == row['source_bytes']
    save(DEST / row['source_file'], data)

for label, folder, artifact_id, expected_zip, expected_run in [
    ('accepted_ninth_history', HISTORY, 17798253619,
     'cde99e96a55406c9e12160a96b1698462a425a9f0300614397bd2d63fc70b7ee', 51662260442),
    ('accepted_bnine_control', BNINE, 17798565726,
     '40c07d740e49170d22ea965ed4ed63c177893e06c80ac3071723266e8e4784e8', 51659490376)]:
    archive = folder / f'artifact{artifact_id}.zip'
    assert sha(archive.read_bytes()) == expected_zip
    with zipfile.ZipFile(archive) as z:
        report_raw = z.read('receipt.json')
        prior_pins_raw = z.read('pins.json')
        prior_runner = z.read('frozen_packet/runner.py')
        report, prior_pins = json.loads(report_raw), json.loads(prior_pins_raw)
        assert int(report['workflow_run']) == expected_run
        assert report['all_requested_module_gates_passed'] is True
        assert report['runner_sha256'] == sha(prior_runner)
        assert report['pins_sha256'] == sha(prior_pins_raw)
        assert prior_pins['runtime'] == p['runtime']
        assert prior_pins['resource_limits'] == p['resource_limits']
        deps = {r['module']: r for r in p['dependencies']}
        assert all(deps.get(r['module']) == r for r in prior_pins['dependencies'])
        p['accepted_research_artifacts'][label] = {
            'artifact_id': artifact_id, 'run_id': expected_run,
            'run_attempt': int(report['workflow_attempt']),
            'source_commit': report['workflow_commit'], 'zip_sha256': expected_zip,
            'aggregate_status': report['status'], 'receipt_sha256': sha(report_raw),
            'pins_sha256': sha(prior_pins_raw), 'runner_sha256': sha(prior_runner),
            'expected_conclusion': 'success'}
        states = {r['module']: r for r in report['modules']}
        for target in prior_pins['modules']:
            module = target['module']
            state = states[module]
            assert state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
            source_name = 'frozen_packet/' + target['source_file']
            object_name = 'candidate_objects/' + module.replace('.', '/') + '.olean'
            source, obj = z.read(source_name), z.read(object_name)
            assert sha(source) == target['source_sha256'] == state['source_sha256']
            assert state['same_object'] is True
            assert all(state[k] == sha(obj) for k in [
                'object_sha256_before_replay', 'object_sha256_after_replay',
                'object_sha256_after_audit'])
            relative = 'accepted_research_sources/' + module.replace('.', '/') + '.lean.txt'
            save(DEST / relative, source)
            p['accepted_research_modules'].append({
                'module': module, 'artifact_label': label,
                'module_status': state['status'],
                'source_file': relative, 'source_file_in_artifact': source_name,
                'source_sha256': sha(source), 'source_bytes': len(source),
                'object_file_in_artifact': object_name,
                'object_sha256': sha(obj), 'object_bytes': len(obj),
                'audited_endpoints': target['audited_endpoints']})

p['modules'] = []
for name, expected in zip(NAMES, HASHES):
    module = 'P196Research13.' + name
    data = (ROOT / 'p196_nonfull_b/lean/P196Research13' / (name + '.lean')).read_bytes()
    assert sha(data) == expected
    text = data.decode()
    names = [module + '.' + x for x in re.findall(r'^theorem\s+([^\s:(]+)', text, re.M)]
    source_file = 'sources/P196Research13/' + name + '.lean.txt'
    audit_file = 'audits/' + name + '.lean.txt'
    save(DEST / source_file, data)
    save(DEST / audit_file, 'import ' + module + '\n' + ''.join(
        '#print axioms ' + x + '\n' for x in names))
    p['modules'].append({'module': module, 'namespace': module,
        'source_file': source_file, 'source_sha256': sha(data), 'source_bytes': len(data),
        'imports': imports(text), 'audit_file': audit_file, 'audited_endpoints': names,
        'compile_mode': 'fresh_compile', 'allowed_axioms': p['allowed_axioms']})
assert [len(r['audited_endpoints']) for r in p['modules']] == [4, 1, 7, 9]

# Derive the full closure from the four actual sources, never a guessed superset.
candidate = {r['module']: (DEST / r['source_file']).read_text() for r in p['modules']}
research = {r['module']: (DEST / r['source_file']).read_text()
            for r in p['accepted_research_modules']}
old = {r['module']: r for r in p['dependencies']}
todo, new_seen, research_seen, old_seen = list(candidate), set(), set(), set()
while todo:
    module = todo.pop()
    if module in candidate:
        if module in new_seen:
            continue
        new_seen.add(module)
        todo.extend(imports(candidate[module]))
    elif module in research:
        if module in research_seen:
            continue
        research_seen.add(module)
        todo.extend(imports(research[module]))
    elif module in old:
        if module in old_seen:
            continue
        old_seen.add(module)
        todo.extend(old[module]['imports'])
    else:
        assert module in ['Std', 'Lean', 'Init'] or module.startswith(('Std.', 'Lean.', 'Init.')), module
assert new_seen == set(candidate)
assert research_seen == set(research) and len(research) == 48
assert old_seen == set(old) and len(old) == 91

p.update(schema='p196-r13-tenth-history-and-fibre-v1', module_count=4,
    preparation_hold=True, prior_source_checkpoint='a09609be31e15a6c59ff4e8584e58f4a94941484',
    workflow_file='serotine13-tenth-fibre-independent.yml',
    claims={'accepted_native_stages_repeated': False, 'canonical_whole_project_pass': False,
            'checker_rebuilt': False, 'new_theorems_already_verified': False,
            'p196_proved_or_disproved': False, 'runtime_rebuilt': False,
            'control_seeds_in_actual196_orbit': False},
    scope={'new_modules': 4, 'new_public_endpoints': 21,
           'accepted_p196_modules': 91, 'accepted_research_modules': 48,
           'actual196_tenth_history': {'minimum_t': 110, 'minimum_m': 4, 'delta': 1,
               'all_original_coefficient_joins_retained': True},
           'different_seed_controls': {
               'seeds': ['5199992249998500581000', '5690942997630530090000'],
               'widths': [22,22,23,23,23,23,24,25,25,25,25,26],
               'clock': [0,1,0,0,0,1,1,0,0,0,1], 'first_palindrome_step': 11,
               'current_parameter_m': 8, 'mod9_phase_shift': 1,
               'full_original_fibres_retained': True, 'actual196_membership_claimed': False},
           'pending_second_branch_17_module_included': False,
           'literal_seed_obstruction_included': False,
           'accepted_native_stages_repeated': 0})

# Reuse the actual successful controller's stage implementations.
runner = (HISTORY / 'evidence/frozen_packet/runner.py').read_text()
original_runner = runner
runner = replace_once(runner,
    '"""Verify the three remaining actual-history consumers using44 accepted research objects.',
    '"""Verify four new tenth-history and exact-fibre modules using48 accepted research objects.')
runner = replace_once(runner,
    "MODULES = ['P196Research13.' + name for name in [\n    'BEightPrefixActual', 'BDeltaOneEighthClock', 'BDeltaOneNinthClock']]\nNAMESPACES = {module: ('P196Research13.BEightPrefix' if module == 'P196Research13.BEightPrefixActual' else module)\n              for module in MODULES}",
    "MODULES = ['P196Research13.' + name for name in [\n    'BDeltaOneTenthProfiles', 'BDeltaOneTenthClock', 'BTenthFibreCore', 'BTenthFibreActual']]\nNAMESPACES = {module: module for module in MODULES}")
replacements = {
    "self.p['schema'] == 'p196-r13-delta-one-history-consumers-continuation-v2', 'fixed three-consumer continuation schema'":
    "self.p['schema'] == 'p196-r13-tenth-history-and-fibre-v1', 'fixed four-module tenth-history and fibre schema'",
    "self.p['module_count'] == 3": "self.p['module_count'] == 4",
    "'exact three remaining consumers in dependency order'": "'exact four new modules in dependency order'",
    "'serotine13-delta-one-history-continuation.yml'": "'serotine13-tenth-fibre-independent.yml'",
    "'only three remaining mathematical targets'": "'only four new mathematical targets'",
    "len(audited) == 4, 'exact four remaining public consumer endpoints'":
    "len(audited) == 21, 'exact21 public endpoints across four new modules'",
    "== 44,\n                'exact44 accepted research dependencies'":
    "== 48,\n                'exact48 accepted research dependencies'",
    "'accepted_history_core': 39, 'accepted_prefix_core': 4, 'accepted_earlier_history': 1},\n                'complete39, passed4 prefix subresults, and passed EarlierClock only'":
    "'accepted_history_core': 39, 'accepted_prefix_core': 4, 'accepted_earlier_history': 1,\n            'accepted_ninth_history': 3, 'accepted_bnine_control': 1},\n                'exact accepted39, prefix4, Earlier1, ninth3, and BNine1 subresults'",
    "candidate_module_count=3, audited_declaration_count=4,\n            accepted_research_dependency_count=44":
    "candidate_module_count=4, audited_declaration_count=21,\n            accepted_research_dependency_count=48",
    "'exact complete closure: three new,91 accepted P196,44 accepted research'":
    "'exact complete closure: four new,91 accepted P196,48 accepted research'",
    "self.report['proof_module_compilations'] == 3 and\n                self.report['mathematical_module_replays'] == 3 and\n                self.report['imported_audit_compilations'] == 3 and\n                self.report['native_processes_started'] == 9, 'all9 remaining native stages completed'":
    "self.report['proof_module_compilations'] == 4 and\n                self.report['mathematical_module_replays'] == 4 and\n                self.report['imported_audit_compilations'] == 4 and\n                self.report['native_processes_started'] == 12, 'all12 new native stages completed'",
    "'all44 accepted research objects unchanged'": "'all48 accepted research objects unchanged'",
    "status='ACTUAL196_DELTA_ONE_NINTH_HISTORY_GATES_PASSED', phase='complete',\n            complete_certificate_verified=False, history_consumers_verified=True,":
    "status='TENTH_HISTORY_AND_FIBRE_GATES_PASSED', phase='complete',\n            complete_certificate_verified=False, tenth_history_consumers_verified=True,\n            different_seed_fibre_controls_verified=True, control_actual196_membership_claimed=False,"
}
for old_text, new_text in replacements.items():
    runner = replace_once(runner, old_text, new_text)
assert "== 44" not in runner and 'all9 remaining' not in runner
save(DEST / 'runner.py', runner)

for helper in ['accepted_objects.py', 'runtime_reuse.py']:
    save(DEST / helper, (HISTORY / 'evidence/frozen_packet' / helper).read_bytes())
accepted_research = (HISTORY / 'evidence/frozen_packet/accepted_research.py').read_text()
accepted_research = replace_once(accepted_research,
    "== 44, 'exact44 accepted research objects'", "== 48, 'exact48 accepted research objects'")
accepted_research = replace_once(accepted_research,
    "self.report['prior_compilations_reused'] = 44", "self.report['prior_compilations_reused'] = 48")
save(DEST / 'accepted_research.py', accepted_research)

reviews = ['BTenthFibreActual_argument.md', 'BTenthFibreActual_source_receipt.json',
           'BDeltaOneTenth_independent_source_review.json']
for name in reviews:
    save(DEST / 'source_reviews' / name,
         (ROOT / 'p196_nonfull_b/research/notes' / name).read_bytes())

readme = '''# Held tenth-history and coefficient-fibre gate

Preparation only. No native proof process has started for these four modules.

This packet verifies exactly BDeltaOneTenthProfiles (4 public endpoints),
BDeltaOneTenthClock (1), BTenthFibreCore (7), and BTenthFibreActual (9), in that order.
The actual196 consumer retains every coefficient in its original t-10 to t-9 join.
The two ordinary controls are different seeds and assert no actual196 membership.
Their complete later histories reuse the accepted BNine object; no old trace proof
or finite graph census is repeated.

The exact closure contains91 accepted P196 modules and48 accepted research modules.
The latter includes the genuine passed ninth-history continuation from run51662260442
and BNine from run51659490376, as well as the existing accepted39, prefix4, and Earlier1.
Every selected source/object/receipt/log identity is checked before use. Previously
failed aggregate receipts remain failed; only their individually passed subresults
are reused. The original compiler and official checker are reused unchanged.

Each of the four new modules receives strict compilation, an official same-object
replay with the module as the sole argument, and an independent import-only audit.
The exact21 public theorem names are required, and only the three standard Lean
axioms are allowed. Native stages retain8GiB,1200CPU seconds,1200wall seconds, one
process. No accepted proof is compiled or replayed again.

The packet has preparation_hold=true. Its workflow exists only as a text template,
outside .github/workflows. No branch or ref is updated by this preparation.
The older pending17-endpoint second-branch control and literal-seed obstruction
remain preserved source-only and are not native targets or imported dependencies.
'''
save(DEST / 'README.md', readme)

p['prepared_files'] = {str(path.relative_to(DEST)): sha(path.read_bytes())
    for path in sorted(DEST.rglob('*')) if path.is_file()}
write_json(DEST / 'pins.json', p)
for path in DEST.glob('*.py'):
    ast.parse(path.read_text(), filename=str(path))

def functions(text):
    tree = ast.parse(text)
    return {n.name: ast.dump(n, include_attributes=False)
            for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}

base_functions, new_functions = functions(original_runner), functions(runner)
for name in ['run_native', 'parse_axioms', 'artifact_path', 'dedup', 'main']:
    assert base_functions[name] == new_functions[name], name
assert (DEST / 'accepted_objects.py').read_bytes() == (HISTORY / 'evidence/frozen_packet/accepted_objects.py').read_bytes()
assert (DEST / 'runtime_reuse.py').read_bytes() == (HISTORY / 'evidence/frozen_packet/runtime_reuse.py').read_bytes()

receipt = {'status': 'PREPARED_SOURCE_ONLY_PENDING_REVIEW',
    'created_at_utc': datetime.now(timezone.utc).isoformat(),
    'candidate_count': 4, 'public_endpoint_count': 21,
    'old_p196_dependency_count': 91, 'accepted_research_dependency_count': 48,
    'old_evidence_counts': dict(Counter(r['evidence'] for r in p['dependencies'])),
    'accepted_research_artifact_counts': dict(Counter(r['artifact_label'] for r in p['accepted_research_modules'])),
    'exact_candidate_source_sha256': dict(zip(NAMES, HASHES)),
    'native_processes_started': 0, 'ref_updates': 0,
    'runner_sha256': sha(runner.encode()), 'pins_sha256': sha((DEST / 'pins.json').read_bytes()),
    'base_successful_runner_sha256': sha(original_runner.encode()),
    'base_run_id': 51662260442,
    'unchanged_ast_functions': ['run_native', 'parse_axioms', 'artifact_path', 'dedup', 'main'],
    'byte_identical_helpers': ['accepted_objects.py', 'runtime_reuse.py'],
    'accepted_research_helper_delta': 'Only final exact count44->48 and reused compilation count44->48.',
    'local_accepted_object_copies_created': 0,
    'source_packet': str(DEST)}
write_json(CI / 'preparation_receipt.json', receipt)
print(json.dumps(receipt, indent=2))
