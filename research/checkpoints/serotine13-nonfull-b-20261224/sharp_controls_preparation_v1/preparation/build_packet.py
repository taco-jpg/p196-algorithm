"""Bind exactly twelve reviewed sources to genuine accepted prerequisites."""
from pathlib import Path
from collections import Counter
import ast, copy, difflib, hashlib, json, shutil

W = Path('/workspace/scratch/4b38b451f007')
B = W / 'nonfull_b_sharp_controls_v1'
G, CI = B / 'gate', B / 'ci'
A = W / 'nonfull_b_fourteenth_center_run51702638104'
F = A / 'evidence/frozen_packet'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
read = lambda path: json.loads(path.read_text())


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def diff(before, after, name):
    (CI / (name + '.diff')).write_text(''.join(difflib.unified_diff(
        before.splitlines(keepends=True), after.splitlines(keepends=True),
        fromfile='actual_v6/' + name, tofile='fixed_twelve/' + name)))


def function_span(text, name):
    node = next(node for node in ast.walk(ast.parse(text))
                if isinstance(node, ast.FunctionDef) and node.name == name)
    lines = text.splitlines(keepends=True)
    return sum(map(len, lines[:node.lineno - 1])), sum(map(len, lines[:node.end_lineno]))


CI.mkdir(parents=True, exist_ok=True)
assert not (G / 'pins.json').exists(), 'preserve every previously frozen packet'
bindings = read(B / 'preparation/staged_input_bindings.json')
original = read(A / 'evidence/pins.json')
accepted = read(A / 'accepted_tuples.json')
report = read(A / 'evidence/receipt.json')
p = copy.deepcopy(original)
p.update(schema='p196-r13-sharp-controls-v1', workflow_file='serotine13-sharp-controls-v1.yml',
    module_count=12, modules=bindings['targets'], preparation_hold=True,
    accepted_research_modules=bindings['accepted_research_modules'],
    accepted_research_artifacts=bindings['accepted_research_artifacts'],
    prior_source_checkpoint='8819d16cee845511a91a319d927806df1cb78c4c')
prior = dict(artifact_pin=accepted['artifact_pin'], files={},
    selected_newly_accepted_modules=[row['module'] for row in bindings['selected_current_history']],
    original_accepted_modules=7, original_accepted_endpoints=13,
    original_native_processes=21, repeated_native_stages=0)
inputs = {name: A / 'evidence' / name for name in ['receipt.json', 'pins.json', 'frozen_packet/runner.py']}
inputs['accepted_tuples.json'] = A / 'accepted_tuples.json'
inputs['additional_controls_handoff.json'] = W / 'p196_next_sharp_acceptance_handoff_v1/accepted_controls_handoff.json'
inputs.update({'logs/' + step['label'] + '.log': A / 'evidence/logs' / (step['label'] + '.log')
               for step in report['steps']})
assert len(inputs) == 26
for name, source in inputs.items():
    raw = source.read_bytes()
    relative = 'prior_history_acceptance/' + name
    target = G / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    prior['files'][name] = dict(path=relative, bytes=len(raw), sha256=sha(raw))
p['prior_history_acceptance'] = prior
p['scope'] = dict(new_modules=12, new_public_endpoints=50, full_type_imported_examples=50,
    accepted_p196_modules=93, accepted_research_modules=79, accepted_phase_original_modules=7,
    accepted_sharp_guard_modules=1, accepted_fourteenth_prefix_modules=3,
    accepted_native_stages_repeated=0, fresh_mathematical_compilations=12,
    fresh_official_replays=12, fresh_imported_audits=12, fresh_native_processes=36,
    newly_accepted_history_inputs_used=2, unused_current_history_inputs=5,
    revived_already_accepted_research_inputs=2, additional_already_accepted_control_inputs=3,
    omitted_unneeded_width_phase_object=1, p196_proved_or_disproved=False,
    saved_core_scope='Only the explicitly displayed finite core; no extraction/completeness or original196 exclusion claim.')
p['source_closure_derived'] = dict(external_module_count=183,
    source_only_derivation_sha256=sha((B / 'preparation/derived_dependency_closure.json').read_bytes()),
    original_exact_source_inventory_sha256=bindings['derived_closure']['original_source_inventory_sha256'],
    original_exact_source_catalog_sha256=bindings['derived_closure']['original_source_catalog_sha256'],
    original_history_pins_sha256=sha((A / 'evidence/pins.json').read_bytes()))
p['source_checkpoints'] = list(original['source_checkpoints']) + [
    dict(commit='61dbe516061991813dee3bdb4cc79894b14c7a79', role='eleven reviewed candidate sources and exact dependency inventory'),
    dict(commit='20eeb87dd80c37d1740ab694179ba5acd2966538', role='three genuine existing control inputs and separate finite-core source supplement'),
    dict(commit='8819d16cee845511a91a319d927806df1cb78c4c', role='seven genuinely accepted history modules; only two needed here')]

s = (F / 'accepted_research.py').read_text()
assert s.count("== 73, 'exact73 accepted research objects'") == 1
assert s.count("['prior_compilations_reused'] = 73") == 1
s = s.replace("== 73, 'exact73 accepted research objects'", "== 79, 'exact79 accepted research objects'")
s = s.replace("['prior_compilations_reused'] = 73", "['prior_compilations_reused'] = 79")
(G / 'accepted_research.py').write_text(s)
diff((F / 'accepted_research.py').read_text(), s, 'accepted_research.py')
s = (F / 'center_continuation.py').read_text()
lo, hi = function_span(s, 'check_prior_center_failure')
body = s[lo:hi].replace('    def check_prior_center_failure(self):\n',
    '    def check_prior_center_failure(self):\n        reference = self.sharp_original_pins\n', 1)
body = body.replace('self.p[', 'reference[')
s = s[:lo] + body + s[hi:]
ast.parse(s)
(G / 'center_continuation.py').write_text(s)
diff((F / 'center_continuation.py').read_text(), s, 'center_continuation.py')
shutil.copyfile(B / 'preparation/sharp_context.py', G / 'sharp_context.py')
s = (F / 'runner.py').read_text()


def replace(before, after):
    global s
    assert s.count(before) == 1, before
    s = s.replace(before, after, 1)


old_doc = s[s.index('"""'):s.index('"""', s.index('"""') + 3) + 3]
replace(old_doc, '"""Verify only twelve reviewed width, time, control and saved-core modules.\n\n'
    'All accepted prerequisites are restored by exact original identity only.\n'
    'Earlier failed aggregates and successful native-stage attribution are preserved.\n'
    'Preparation/identity modes start no compiler, checker, or network request.\n"""')
replace('from center_continuation import CenterContinuation',
    'from center_continuation import CenterContinuation\nfrom sharp_context import SharpContext, declaration_source')
replace('MemoryContinuation, CenterContinuation):', 'MemoryContinuation, CenterContinuation, SharpContext):')
replace("'p196-r13-fourteenth-center-continuation-v6'", "'p196-r13-sharp-controls-v1'")
replace("'serotine13-fourteenth-center-continuation-v6.yml'", "'serotine13-sharp-controls-v1.yml'")
replace('        self.check_prior_center_failure()',
    '        self.check_prior_history_acceptance()\n        self.check_prior_center_failure()')
lo = s.index('MODULES = ')
hi = s.index('\nALLOWED =', lo)
s = s[:lo] + 'MODULES = ' + repr([row['module'] for row in p['modules']]) + '\nNAMESPACES = ' + repr({
    row['module']: row['namespace'] for row in p['modules']}) + s[hi:]
replace("re.findall(r'^theorem\\s+([^\\s:(]+)', source, re.M)",
    "re.findall(r'^theorem\\s+([^\\s:(]+)', declaration_source(source), re.M)")
replace("self.p['module_count'] == 7", "self.p['module_count'] == 12")
replace('len(audited) == 13', 'len(audited) == 50')
replace('candidate_module_count=7, audited_declaration_count=13',
    'candidate_module_count=12, audited_declaration_count=50')
replace("len({r['module'] for r in research}) == 73", "len({r['module'] for r in research}) == 79")
old_counter = dict(sorted(Counter(row['artifact_label'] for row in original['accepted_research_modules']).items()))
new_counter = dict(sorted(Counter(row['artifact_label'] for row in p['accepted_research_modules']).items()))
replace("Counter(r['artifact_label'] for r in research) == " + repr(old_counter),
    "Counter(r['artifact_label'] for r in research) == " + repr(new_counter))
replace('len(set(accepted_names)) == 177', 'len(set(accepted_names)) == 183')
replace('accepted_research_dependency_count=73', 'accepted_research_dependency_count=79')
for key in ['proof_module_compilations', 'mathematical_module_replays', 'imported_audit_compilations']:
    replace("['" + key + "'] == 7", "['" + key + "'] == 12")
replace("['native_processes_started'] == 21, 'all21 still-pending native stages completed'",
    "['native_processes_started'] == 36, 'all36 newly requested native stages completed'")
replace('all84 accepted research, phase, guard and fourteenth objects unchanged',
    'all90 accepted research, phase, guard and fourteenth objects unchanged')
replace("status='FOURTEENTH_HISTORY_FILTER_AND_GUARD_GATES_PASSED'",
    "status='SHARP_WIDTH_CONTROL_AND_SAVED_CORE_GATES_PASSED'")
replace('fourteenth_requested_interfaces_verified=True,\n            conditional_actual196_history_interfaces_verified=True,\n            local_prefix_control_interfaces_verified=True,',
    'requested_width_time_and_control_interfaces_verified=True,\n            conditional_actual196_width_and_time_interfaces_verified=True,\n            explicit_saved_core_rank_interfaces_verified=True,')
s = s.replace('seven remaining', 'twelve reviewed').replace('seven-module', 'twelve-module')
s = s.replace('seven still-pending', 'twelve still-pending')
s = s.replace('exact13 public endpoints', 'exact50 public endpoints')
s = s.replace('exact73 accepted research dependencies', 'exact79 accepted research dependencies')
s = s.replace('73 research', '79 research')
s = s.replace('selected seven additional genuinely completed inputs', 'exact newly selected and previously accepted input families')
ast.parse(s)
(G / 'runner.py').write_text(s)
diff((F / 'runner.py').read_text(), s, 'runner.py')
p['prepared_files'] = {path.relative_to(G).as_posix(): sha(path.read_bytes()) for path in sorted(G.rglob('*'))
    if path.is_file() and path.relative_to(G).as_posix() != 'pins.json' and '__pycache__' not in path.parts}
save(G / 'pins.json', p)
for name in ['root_acceptance_review.json', 'root_acceptance_review.py', 'evidence_review.json',
             'publication_readback.json', 'accepted_tuples.json']:
    shutil.copyfile(A / name, CI / ('original_history_' + name))
for name in ['inventory.json', 'source_identity_catalog.json', 'publication_receipt.json']:
    shutil.copyfile(W / 'p196_next_sharp_sources_inventory_v1' / name, CI / ('source_inventory_' + name))
for name in ['accepted_controls_handoff.json', 'saved_core_supplement.json', 'prospective_twelve_scope.json']:
    shutil.copyfile(W / 'p196_next_sharp_acceptance_handoff_v1' / name, CI / name)
save(CI / 'source_delta_receipt.json', dict(status='HELD_FIXED12_CONTROLLER_PREPARED_NATIVE_PENDING',
    modules=12, endpoints=50, expected_fresh_native_processes=36,
    accepted_closure=[93, 79, 7, 1, 3], unchanged_runtime_caps=True,
    runner_sha256=sha((G / 'runner.py').read_bytes()),
    accepted_research_sha256=sha((G / 'accepted_research.py').read_bytes()),
    center_continuation_sha256=sha((G / 'center_continuation.py').read_bytes()),
    sharp_context_sha256=sha((G / 'sharp_context.py').read_bytes()),
    pins_sha256=sha((G / 'pins.json').read_bytes()), prepared_files=len(p['prepared_files']),
    previous_publication='8819d16cee845511a91a319d927806df1cb78c4c',
    theorem_scan_change='Ignore actual Lean comments; Time113 introductory prose begins with theorem give.',
    sources_and_full_type_audits_unchanged=True, native_processes=0, ref_mutations=0))
print((CI / 'source_delta_receipt.json').read_text())
