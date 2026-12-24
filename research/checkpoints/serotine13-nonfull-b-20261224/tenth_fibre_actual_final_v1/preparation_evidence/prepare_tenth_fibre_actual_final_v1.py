#!/usr/bin/env python3
"""Prepare only the corrected final fibre adapter; no native proof process."""
from pathlib import Path
from collections import Counter
from datetime import datetime, timezone
import ast
import copy
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/4b38b451f007')
EVIDENCE = ROOT / 'nonfull_b_tenth_fibre_run51664353056/evidence'
DEST = ROOT / 'nonfull_b_tenth_fibre_actual_final_hosted_v1'
CI = ROOT / 'nonfull_b_tenth_fibre_actual_final_ci_v1'
TARGET = 'P196Research13.BTenthFibreActual'
CORRECTED = 'f81b4b27c83649380cc4636bae053117888f599928ca4329bd380b52d1b28273'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data if isinstance(data, bytes) else data.encode())


def save_json(path, value):
    save(path, json.dumps(value, indent=2, sort_keys=True) + '\n')


def imports(text):
    return re.findall(r'^import\s+(\S+)', text, re.M)


def once(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new)


assert not DEST.exists() and not CI.exists()
DEST.mkdir()
CI.mkdir()
prior_raw = (EVIDENCE / 'receipt.json').read_bytes()
prior_pins_raw = (EVIDENCE / 'pins.json').read_bytes()
prior_runner_raw = (EVIDENCE / 'frozen_packet/runner.py').read_bytes()
prior, original = json.loads(prior_raw), json.loads(prior_pins_raw)
assert prior['status'] == 'FAILED'
assert prior['phase'] == '03_P196Research13.BTenthFibreActual_compile'
assert prior['native_processes_started'] == 10
assert prior['proof_module_compilations'] == prior['mathematical_module_replays'] == prior['imported_audit_compilations'] == 3
assert sha(prior_runner_raw) == '000aa6af8a38ebb564fb1a23b068d70d6e0aad5f8942279e6818d62138199291'
assert sha(prior_pins_raw) == '459b6a0cd6b956c71a7c666d8ebf49db8ed882fbee7eaa8ebc6d66e6443adf98'

p = copy.deepcopy(original)
research_rows = {r['module']: copy.deepcopy(r) for r in p['accepted_research_modules']}
research_sources = {name: (EVIDENCE / 'frozen_packet' / row['source_file']).read_bytes()
                    for name, row in research_rows.items()}
states = {r['module']: r for r in prior['modules']}
for target in original['modules'][:3]:
    module = target['module']
    source = (EVIDENCE / 'frozen_packet' / target['source_file']).read_bytes()
    obj_path = 'candidate_objects/' + module.replace('.', '/') + '.olean'
    obj = (EVIDENCE / obj_path).read_bytes()
    state = states[module]
    assert state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and state['same_object'] is True
    assert all(state[k] == sha(obj) for k in ['object_sha256_before_replay',
        'object_sha256_after_replay', 'object_sha256_after_audit'])
    assert sha(source) == target['source_sha256'] == state['source_sha256']
    research_rows[module] = {'module': module, 'artifact_label': 'accepted_tenth_partial',
        'module_status': state['status'],
        'source_file': 'accepted_research_sources/' + module.replace('.', '/') + '.lean.txt',
        'source_file_in_artifact': 'frozen_packet/' + target['source_file'],
        'source_sha256': sha(source), 'source_bytes': len(source),
        'object_file_in_artifact': obj_path, 'object_sha256': sha(obj), 'object_bytes': len(obj),
        'audited_endpoints': target['audited_endpoints']}
    research_sources[module] = source

source = (ROOT / 'p196_nonfull_b/research/notes/BTenthFibreActual.compile_repaired.lean.txt').read_bytes()
assert sha(source) == CORRECTED
old_rows = {r['module']: r for r in p['dependencies']}
pending, needed_old, needed_research = imports(source.decode()), set(), set()
while pending:
    name = pending.pop()
    if name in research_rows:
        if name in needed_research:
            continue
        needed_research.add(name)
        pending.extend(imports(research_sources[name].decode()))
    elif name in old_rows:
        if name in needed_old:
            continue
        needed_old.add(name)
        pending.extend(old_rows[name]['imports'])
    else:
        assert name in ['Std', 'Lean', 'Init'] or name.startswith(('Std.', 'Lean.', 'Init.')), name
assert len(needed_old) == 79 and len(needed_research) == 5
assert needed_research == {
    'P196Research13.BDeltaOneIncomingProfiles', 'P196Research13.BDeltaOneNinthProfiles',
    'P196Research13.BDeltaOneTenthProfiles', 'P196Research13.BNineClockControl',
    'P196Research13.BTenthFibreCore'}

p['accepted_dependency_universe'] = copy.deepcopy(original['dependencies'])
p['dependencies'] = [row for row in original['dependencies'] if row['module'] in needed_old]
p['dependency_count'] = 79
p['accepted_research_modules'] = [research_rows[name] for name in sorted(needed_research)]
p['accepted_research_artifacts']['accepted_tenth_partial'] = {
    'artifact_id': 17799987556, 'run_id': 51664353056, 'run_attempt': 1,
    'source_commit': 'cc43c239cf8ebe4d8c3ced3bfa6d2dd93efb39f8',
    'zip_sha256': 'e950ef7792ff3bb1aa957a4f16b1da418d240821846dca746304cba91340aa02',
    'aggregate_status': 'FAILED', 'receipt_sha256': sha(prior_raw),
    'pins_sha256': sha(prior_pins_raw), 'runner_sha256': sha(prior_runner_raw),
    'expected_conclusion': 'failure'}
labels = {r['artifact_label'] for r in p['accepted_research_modules']}
p['accepted_research_artifacts'] = {k: v for k, v in p['accepted_research_artifacts'].items()
                                    if k in labels}
for row in p['accepted_research_modules']:
    save(DEST / row['source_file'], research_sources[row['module']])

target = copy.deepcopy(original['modules'][3])
target.update(source_bytes=len(source), source_sha256=CORRECTED, imports=imports(source.decode()))
p['modules'] = [target]
p['module_count'] = 1
save(DEST / target['source_file'], source)
save(DEST / target['audit_file'], 'import ' + TARGET + '\n' + ''.join(
    '#print axioms ' + name + '\n' for name in target['audited_endpoints']))
assert len(target['audited_endpoints']) == 9

for name in ['receipt.json', 'pins.json']:
    save(DEST / 'prior_failure' / name, (EVIDENCE / name).read_bytes())
save(DEST / 'prior_failure/runner.py', prior_runner_raw)
save(DEST / 'prior_failure/BTenthFibreActual.lean.txt',
     (EVIDENCE / 'frozen_packet' / original['modules'][3]['source_file']).read_bytes())
save(DEST / 'prior_failure/BTenthFibreActual_compile.log',
     (EVIDENCE / 'logs/03_P196Research13.BTenthFibreActual_compile.log').read_bytes())
p['prior_failed_gate'] = {
    'run_id': 51664353056, 'run_attempt': 1,
    'source_commit': 'cc43c239cf8ebe4d8c3ced3bfa6d2dd93efb39f8',
    'receipt_sha256': sha(prior_raw), 'pins_sha256': sha(prior_pins_raw),
    'runner_sha256': sha(prior_runner_raw),
    'failed_source_sha256': original['modules'][3]['source_sha256'],
    'failed_compile_log_sha256': sha((DEST / 'prior_failure/BTenthFibreActual_compile.log').read_bytes()),
    'phase': '03_P196Research13.BTenthFibreActual_compile',
    'successful_modules_preserved': [r['module'] for r in original['modules'][:3]],
    'successful_native_stages': 9, 'failed_native_stages': 1}

p.update(schema='p196-r13-tenth-fibre-actual-final-v1', preparation_hold=True,
    prior_source_checkpoint='ecc47ea13fced2f80bbda9d368e4672d45627c97',
    claims={'accepted_native_stages_repeated': False, 'canonical_whole_project_pass': False,
            'checker_rebuilt': False, 'new_theorems_already_verified': False,
            'p196_proved_or_disproved': False, 'runtime_rebuilt': False,
            'control_seeds_in_actual196_orbit': False},
    scope={'new_modules': 1, 'new_public_endpoints': 9,
           'accepted_p196_modules': 79, 'accepted_research_modules': 5,
           'historical_metadata_universe_p196_modules': 91,
           'different_seed_controls': original['scope']['different_seed_controls'],
           'prior_four_module_aggregate_status': 'FAILED',
           'prior_passed_module_count': 3, 'prior_passed_public_endpoint_count': 12,
           'new_tenth_history_claim': False, 'accepted_native_stages_repeated': 0,
           'pending_second_branch_17_module_included': False,
           'literal_seed_obstruction_included': False})

runner = prior_runner_raw.decode()
runner = once(runner,
    '"""Verify four new tenth-history and exact-fibre modules using48 accepted research objects.',
    '"""Verify only the corrected final fibre adapter using5 accepted research objects.')
runner = once(runner,
    "MODULES = ['P196Research13.' + name for name in [\n    'BDeltaOneTenthProfiles', 'BDeltaOneTenthClock', 'BTenthFibreCore', 'BTenthFibreActual']]",
    "MODULES = ['P196Research13.BTenthFibreActual']")
replacements = {
    "self.p['schema'] == 'p196-r13-tenth-history-and-fibre-v1', 'fixed four-module tenth-history and fibre schema'":
    "self.p['schema'] == 'p196-r13-tenth-fibre-actual-final-v1', 'fixed final fibre adapter continuation schema'",
    "self.p['module_count'] == 4": "self.p['module_count'] == 1",
    "'exact four new modules in dependency order'": "'exact one corrected final adapter'",
    "'only four new mathematical targets'": "'only the corrected final adapter is a native target'",
    "len(audited) == 21, 'exact21 public endpoints across four new modules'":
    "len(audited) == 9, 'exact9 unchanged public endpoints of the final adapter'",
    "== 91,\n                'exact91 accepted P196 dependencies'":
    "== 79,\n                'exact79 accepted P196 dependencies'",
    "{'A6 original ledger': 28,\n            'Gate12 original accepted report; exact source/object key reused': 61,\n            'Gate5 original fresh replay report and exact official ledger': 2}, 'original accepted P196 scope'":
    "{'A6 original ledger': 25,\n            'Gate12 original accepted report; exact source/object key reused': 54}, 'original accepted P196 scope'",
    "== 48,\n                'exact48 accepted research dependencies'":
    "== 5,\n                'exact5 accepted research dependencies'",
    "'accepted_history_core': 39, 'accepted_prefix_core': 4, 'accepted_earlier_history': 1,\n            'accepted_ninth_history': 3, 'accepted_bnine_control': 1},\n                'exact accepted39, prefix4, Earlier1, ninth3, and BNine1 subresults'":
    "'accepted_prefix_core': 2, 'accepted_bnine_control': 1, 'accepted_tenth_partial': 2},\n                'only accepted Incoming/Ninth profiles, BNine, TenthProfiles, and Core'",
    "candidate_module_count=4, audited_declaration_count=21,\n            accepted_research_dependency_count=48":
    "candidate_module_count=1, audited_declaration_count=9,\n            accepted_research_dependency_count=5",
    "'exact complete closure: four new,91 accepted P196,48 accepted research'":
    "'exact complete closure: one corrected adapter,79 accepted P196,5 accepted research'",
    "self.report['proof_module_compilations'] == 4 and\n                self.report['mathematical_module_replays'] == 4 and\n                self.report['imported_audit_compilations'] == 4 and\n                self.report['native_processes_started'] == 12, 'all12 new native stages completed'":
    "self.report['proof_module_compilations'] == 1 and\n                self.report['mathematical_module_replays'] == 1 and\n                self.report['imported_audit_compilations'] == 1 and\n                self.report['native_processes_started'] == 3, 'all3 final-adapter native stages completed'",
    "'all48 accepted research objects unchanged'": "'all5 accepted research objects unchanged'",
    "status='TENTH_HISTORY_AND_FIBRE_GATES_PASSED', phase='complete',\n            complete_certificate_verified=False, tenth_history_consumers_verified=True,":
    "status='TENTH_FIBRE_ACTUAL_FINAL_GATE_PASSED', phase='complete',\n            complete_certificate_verified=False, tenth_history_consumers_verified=False,",
    "dependent_actual196_history_verified=True, p196_proved_or_disproved=False":
    "dependent_actual196_history_verified=False, p196_proved_or_disproved=False"
}
for a, b in replacements.items():
    runner = once(runner, a, b)
runner = once(runner, '        self.check_closure(use_restored=False)\n',
              '        self.check_prior_failure()\n        self.check_closure(use_restored=False)\n')

start = runner.index('    def dedup(self):\n')
end = runner.index('    def artifact_path(self, label, pin):\n', start)
runner = runner[:start] + '''    def check_prior_failure(self):
        pin = self.p['prior_failed_gate']
        report_raw = self.source_file('prior_failure/receipt.json').read_bytes()
        pins_raw = self.source_file('prior_failure/pins.json').read_bytes()
        original_runner = self.source_file('prior_failure/runner.py').read_bytes()
        require(digest(report_raw) == pin['receipt_sha256'] and
                digest(pins_raw) == pin['pins_sha256'] and
                digest(original_runner) == pin['runner_sha256'], 'exact prior failed controller evidence')
        report, old = json.loads(report_raw), json.loads(pins_raw)
        require(report['status'] == 'FAILED' and report['phase'] == pin['phase'] ==
                '03_P196Research13.BTenthFibreActual_compile', 'only the original failed final compile')
        require(report['workflow_commit'] == pin['source_commit'] and
                int(report['workflow_run']) == pin['run_id'] == 51664353056 and
                int(report['workflow_attempt']) == pin['run_attempt'] == 1,
                'exact original failed source/run/attempt')
        require(report['runner_sha256'] == pin['runner_sha256'] and
                report['pins_sha256'] == pin['pins_sha256'], 'original executed inputs')
        require(report['native_processes_started'] == 10 and
                all(report[k] == 3 for k in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']),
                'preserve all nine completed native stages and the failed tenth')
        require([r['module'] for r in old['modules']] == [
            'P196Research13.BDeltaOneTenthProfiles', 'P196Research13.BDeltaOneTenthClock',
            'P196Research13.BTenthFibreCore', 'P196Research13.BTenthFibreActual'],
            'exact original four-module inventory')
        require([r['module'] for r in report['modules']] == [r['module'] for r in old['modules']] and
                all(r['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
                    for r in report['modules'][:3]) and report['modules'][3]['status'] == 'STARTING',
                'only the final module remains unaccepted')
        require(old['modules'][3]['audited_endpoints'] == self.p['modules'][0]['audited_endpoints'] and
                old['modules'][3]['source_sha256'] == pin['failed_source_sha256'],
                'unchanged nine public endpoints and exact failed source')
        require(digest(self.source_file('prior_failure/BTenthFibreActual.lean.txt').read_bytes()) ==
                pin['failed_source_sha256'], 'preserved original failed Lean source')
        stages = report['steps']
        require(len(stages) == 10 and all(s['status'] == 'PASSED' and s['exit'] == 0 and
                not s['wall_timeout'] for s in stages[:9]), 'exact nine prior completed stages')
        failed = stages[9]
        require(failed['label'] == pin['phase'] and failed['status'] == 'FAILED' and
                failed['exit'] == 1 and not failed['wall_timeout'] and
                failed['limits'] == self.p['resource_limits'], 'actual prior failed Lean elaboration')
        require(digest(self.source_file('prior_failure/BTenthFibreActual_compile.log').read_bytes()) ==
                pin['failed_compile_log_sha256'] == failed['log_sha256'], 'exact actual error log')
        universe = self.p['accepted_dependency_universe']
        require(universe == old['dependencies'] and len(universe) ==
                len({r['module'] for r in universe}) == 91, 'exact historical metadata universe')
        by_name = {r['module']: r for r in universe}
        require(all(by_name.get(r['module']) == r for r in self.p['dependencies']),
                'current79 imports are exact historical accepted tuples')
        self.report['prior_failed_execution_preserved'] = {
            'run_id': pin['run_id'], 'aggregate_status': report['status'],
            'passed_module_count': 3, 'passed_native_stages': 9, 'failed_native_stages': 1,
            'native_stages_repeated': 0, 'historical_metadata_modules_not_all_restored': 91}

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Frozen final-adapter packet held for coordinated review and release')
        require(os.environ.get('GITHUB_REF') == self.p['workflow_ref'], 'exact coordinated existing ref')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'no automatic repeated workflow attempts')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        previous = [run for run in runs['workflow_runs'] if run['id'] != current]
        pin = self.p['prior_failed_gate']
        require(len(previous) == 1 and previous[0]['id'] == pin['run_id'],
                'only the exact original completed failure may precede this continuation')
        run = previous[0]
        require(run['status'] == 'completed' and run['conclusion'] == 'failure' and
                run['head_sha'] == pin['source_commit'] and run['run_attempt'] == pin['run_attempt'],
                'do not duplicate any active, successful, or different prior run')

''' + runner[end:]
save(DEST / 'runner.py', runner)

for name in ['accepted_objects.py', 'runtime_reuse.py']:
    save(DEST / name, (EVIDENCE / 'frozen_packet' / name).read_bytes())
helper = (EVIDENCE / 'frozen_packet/accepted_research.py').read_text()
helper = once(helper, "all_deps = {r['module']: r for r in self.p['dependencies']}",
              "all_deps = {r['module']: r for r in self.p['accepted_dependency_universe']}")
helper = once(helper, "'original research P196 dependencies are exact current accepted subset'",
              "'original research P196 metadata matches the exact pinned historical universe'")
helper = once(helper, "== 48, 'exact48 accepted research objects'", "== 5, 'exact5 accepted research objects'")
helper = once(helper, "self.report['prior_compilations_reused'] = 48",
              "self.report['prior_compilations_reused'] = 5")
save(DEST / 'accepted_research.py', helper)

notes = ROOT / 'p196_nonfull_b/research/notes'
for name in ['BTenthFibreActual.compile_repair.diff', 'BTenthFibreActual_compile_repair.json',
             'BTenthFibreActual.root_source_review.json']:
    save(DEST / 'source_reviews' / name, (notes / name).read_bytes())
assert sha((DEST / 'source_reviews/BTenthFibreActual.root_source_review.json').read_bytes()) == \
    '97deed098fab3a6ccf4101344eaaa1166472f50e9743e6a79b02cdec1461d4ac'

save(DEST / 'README.md', '''# Held final fibre adapter continuation

Only the corrected BTenthFibreActual module and its unchanged9 public endpoints
receive new native stages. Sourcef81b4b27 fixes the actual elaboration diagnostics;
no public statement or Lean heartbeat limit is changed. Root source review and
the original failed source/log are preserved.

The exact proof import closure is79 accepted P196 modules plus5 accepted research
objects: IncomingProfiles, NinthProfiles, TenthProfiles, BNineClockControl, and
BTenthFibreCore. TenthClock and the six/eight-row certificates are not restored or
replayed by this continuation. The historical91-row dependency universe is metadata
only, pinned to the original failed gate's full accepted environment. It lets the
reuse validator bind original receipts without enlarging the actual import closure.

Run51664353056 remains FAILED as an aggregate. Its first3 modules passed9 native
stages and12 public audits. Two are imported here by exact accepted object identity;
the third accepted result is preserved separately. None is rerun. The sole allowed
prior workflow execution is that exact completed failure, with the original source,
receipt, commands, and failure log pinned. Any other prior execution blocks this packet.

The new target must pass strict Lean compilation, sole-module same-object official
replay, and a separate imported9-endpoint audit. Only standard Lean axioms are
allowed. Original8GiB/1200second single-process caps and Lean4.19.0 remain unchanged.
The two controls are different seeds; no actual196 membership is claimed.

Preparation only: preparation_hold=true, no ref update or native process.
''')
p['prepared_files'] = {str(q.relative_to(DEST)): sha(q.read_bytes())
    for q in sorted(DEST.rglob('*')) if q.is_file()}
save_json(DEST / 'pins.json', p)

for q in DEST.glob('*.py'):
    ast.parse(q.read_text())
def functions(text):
    return {x.name: ast.dump(x, include_attributes=False) for x in ast.walk(ast.parse(text))
            if isinstance(x, ast.FunctionDef)}
before, after = functions(prior_runner_raw.decode()), functions(runner)
for name in ['run_native', 'parse_axioms', 'artifact_path', 'main']:
    assert before[name] == after[name], name
receipt = {'status': 'HELD_SOURCE_ONLY_PREPARATION_COMPLETE',
    'prepared_at_utc': datetime.now(timezone.utc).isoformat(),
    'candidate_count': 1, 'public_endpoint_count': 9,
    'accepted_p196_imports': 79, 'accepted_research_imports': 5,
    'historical_metadata_universe_count': 91,
    'research_counts': dict(Counter(r['artifact_label'] for r in p['accepted_research_modules'])),
    'p196_evidence_counts': dict(Counter(r['evidence'] for r in p['dependencies'])),
    'candidate_source_sha256': CORRECTED,
    'runner_sha256': sha(runner.encode()), 'pins_sha256': sha((DEST / 'pins.json').read_bytes()),
    'accepted_research_helper_sha256': sha(helper.encode()),
    'unchanged_ast_functions': ['run_native', 'parse_axioms', 'artifact_path', 'main'],
    'byte_identical_helpers': ['accepted_objects.py', 'runtime_reuse.py'],
    'new_controller_logic': ['Exact original failed-gate binding and sole-prior-run dedup.',
                            'Historical metadata universe validates old receipts; current closure remains79+5.'],
    'native_processes_started': 0, 'ref_updates': 0, 'accepted_objects_copied': 0}
save_json(CI / 'preparation_receipt.json', receipt)
print(json.dumps(receipt, indent=2))
