"""Prepare only the eleven remaining targets, reusing the accepted From100 object."""
from pathlib import Path
from collections import Counter
import ast, copy, difflib, hashlib, json, re, shutil
W = Path('/workspace/scratch/4b38b451f007')
B = W / 'nonfull_b_sharp_continuation_v2'
G, CI = B / 'gate', B / 'ci'
A = W / 'nonfull_b_sharp_controls_run51705308456'
F = A / 'evidence/frozen_packet'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
read = lambda path: json.loads(path.read_text())

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

def diff(before, after, name):
    (CI / (name + '.diff')).write_text(''.join(difflib.unified_diff(
        before.splitlines(keepends=True), after.splitlines(keepends=True),
        fromfile='actual_sharp_v1/' + name, tofile='remaining_eleven/' + name)))

def function_span(text, name):
    node = next(node for node in ast.walk(ast.parse(text))
                if isinstance(node, ast.FunctionDef) and node.name == name)
    lines = text.splitlines(keepends=True)
    return sum(map(len, lines[:node.lineno - 1])), sum(map(len, lines[:node.end_lineno]))

CI.mkdir(parents=True, exist_ok=True)
assert not G.exists(), 'preserve any previously frozen candidate'
original = read(A / 'evidence/pins.json')
accepted = read(A / 'accepted_tuples.json')
report = read(A / 'evidence/receipt.json')
assert report['status'] == 'FAILED' and len(accepted['modules']) == 1
for name, identity in original['prepared_files'].items():
    raw = (F / name).read_bytes()
    assert sha(raw) == identity
    dst = G / name
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(raw)
p = copy.deepcopy(original)
p.update(schema='p196-r13-sharp-continuation-v2', workflow_file='serotine13-sharp-continuation-v2.yml',
    module_count=11, modules=copy.deepcopy(original['modules'][1:]), preparation_hold=True,
    prior_source_checkpoint='90fb3a7d65be0bb615cf833ae3976d6fc9201976')
repairs = {
    'P196Research13.BOriginalTime113': (W / 'p196_original_time113_membership_repair_v1',
        '1e391289bb7a23ee8064eab7402d6d7703b5ab41ddfa46b828e0a887752d0e58'),
    'P196Research13.BOriginalTime119': (W / 'p196_original_time119_membership_repair_v1',
        '16c3afb940098fd55077b52e114a71dea402e3190ac943a69ae83c1655042d67'),
}
for row in p['modules']:
    if row['module'] in repairs:
        directory, expected = repairs[row['module']]
        raw = (directory / (row['module'].split('.')[-1] + '.lean.txt')).read_bytes()
        assert sha(raw) == expected
        (G / row['source_file']).write_bytes(raw)
        row.update(source_sha256=sha(raw), source_bytes=len(raw))
        shutil.copytree(directory, CI / 'source_repairs' / row['module'].split('.')[-1])
shutil.copytree(W / 'p196_original_membership_repairs_review_v1', CI / 'source_repairs/root_review')
hand = accepted['modules'][0]
module = hand['module']
row = dict(module=module, artifact_label='accepted_from100_width',
    audited_endpoints=hand['audited_endpoints'], module_status=hand['module_status'],
    source_file='accepted_research_sources/' + module.replace('.', '/') + '.lean.txt',
    source_file_in_artifact=hand['source_file_in_artifact'], source_bytes=hand['source_bytes'],
    source_sha256=hand['source_sha256'], object_bytes=hand['object_bytes'],
    object_sha256=hand['object_sha256'], object_file_in_artifact=hand['object_file_in_artifact'],
    full_type_audit=dict(schema='original-full-type-audit-v1',
        file='accepted_research_audits/' + module + '.ImportedAudit.lean.txt',
        bytes=hand['audit_bytes'], sha256=hand['audit_sha256'], typed_examples=2))
p['accepted_research_modules'].append(row)
p['accepted_research_artifacts']['accepted_from100_width'] = accepted['artifact_pin']
for name, original_name in [(row['source_file'], hand['source_file_in_artifact']),
        (row['full_type_audit']['file'], hand['audit_file_in_artifact'])]:
    dst = G / name
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes((A / 'evidence' / original_name).read_bytes())
prior = dict(artifact_pin=accepted['artifact_pin'], files={},
    original_requested_modules=12, original_requested_endpoints=50,
    original_accepted_modules=1, original_accepted_endpoints=2,
    original_native_processes=4, accepted_native_stages_repeated=0,
    observed_failed_module='P196Research13.BOriginalTime113',
    predictive_unattempted_module='P196Research13.BOriginalTime119')
inputs = {name: A / 'evidence' / name for name in ['receipt.json', 'pins.json', 'frozen_packet/runner.py']}
inputs['accepted_tuples.json'] = A / 'accepted_tuples.json'
inputs.update({'logs/' + step['label'] + '.log': A / 'evidence/logs' / (step['label'] + '.log')
               for step in report['steps']})
inputs.update({'frozen_packet/' + row['source_file']: F / row['source_file']
               for row in original['modules'] if row['module'] in repairs})
assert len(inputs) == 10
for name, source in inputs.items():
    raw = source.read_bytes()
    relative = 'prior_sharp_failure/' + name
    dst = G / relative
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_bytes(raw)
    prior['files'][name] = dict(path=relative, bytes=len(raw), sha256=sha(raw))
p['prior_sharp_failure'] = prior
p['scope'] = dict(new_modules=11, new_public_endpoints=48, full_type_imported_examples=48,
    accepted_p196_modules=93, accepted_research_modules=80, accepted_phase_original_modules=7,
    accepted_sharp_guard_modules=1, accepted_fourteenth_prefix_modules=3,
    accepted_native_stages_repeated=0, fresh_mathematical_compilations=11,
    fresh_official_replays=11, fresh_imported_audits=11, fresh_native_processes=33,
    accepted_from100_modules_reused=1, accepted_from100_endpoints_reused=2,
    original_failed_sharp_aggregate_preserved=True, time113_observed_error_repaired=True,
    time119_predictive_source_correction=True, time119_original_failure_claimed=False,
    p196_proved_or_disproved=False, saved_core_scope=original['scope']['saved_core_scope'])
p['source_checkpoints'] = list(original['source_checkpoints']) + [dict(
    commit='90fb3a7d65be0bb615cf833ae3976d6fc9201976',
    role='genuine From100 object and original three-stage acceptance; aggregate failure preserved'), dict(
    commit='48f4440154ba8eb89a99163baea6eb2b84a03bc8',
    role='reviewed proof-only observed Time113 and predictive Time119 normalization repairs')]

s = (F / 'accepted_research.py').read_text()
assert s.count("== 79, 'exact79 accepted research objects'") == 1
assert s.count("['prior_compilations_reused'] = 79") == 1
s = s.replace("== 79, 'exact79 accepted research objects'", "== 80, 'exact80 accepted research objects'")
s = s.replace("['prior_compilations_reused'] = 79", "['prior_compilations_reused'] = 80")
(G / 'accepted_research.py').write_text(s)
diff((F / 'accepted_research.py').read_text(), s, 'accepted_research.py')
s = (F / 'sharp_context.py').read_text()
lo, hi = function_span(s, 'check_prior_history_acceptance')
body = s[lo:hi].replace('    def check_prior_history_acceptance(self):\n',
    '    def check_prior_history_acceptance(self):\n        reference = self.sharp_continuation_original_pins\n', 1)
body = body.replace('self.p[', 'reference[')
s = s[:lo] + body + s[hi:]
ast.parse(s)
(G / 'sharp_context.py').write_text(s)
diff((F / 'sharp_context.py').read_text(), s, 'sharp_context.py')
shutil.copyfile(B / 'preparation/sharp_continuation.py', G / 'sharp_continuation.py')
s = (F / 'runner.py').read_text()

def replace(before, after):
    global s
    assert s.count(before) == 1, before
    s = s.replace(before, after, 1)

replace('from sharp_context import SharpContext, declaration_source',
    'from sharp_context import SharpContext, declaration_source\nfrom sharp_continuation import SharpContinuation')
replace('CenterContinuation, SharpContext):', 'CenterContinuation, SharpContext, SharpContinuation):')
replace("'p196-r13-sharp-controls-v1'", "'p196-r13-sharp-continuation-v2'")
replace("'serotine13-sharp-controls-v1.yml'", "'serotine13-sharp-continuation-v2.yml'")
replace('        self.check_prior_history_acceptance()',
    '        self.check_prior_sharp_failure()\n        self.check_prior_history_acceptance()')
lo = s.index('MODULES = ')
hi = s.index('\nALLOWED =', lo)
s = s[:lo] + 'MODULES = ' + repr([row['module'] for row in p['modules']]) + '\nNAMESPACES = ' + repr({
    row['module']: row['namespace'] for row in p['modules']}) + s[hi:]
replace("self.p['module_count'] == 12", "self.p['module_count'] == 11")
replace('len(audited) == 50', 'len(audited) == 48')
replace('candidate_module_count=12, audited_declaration_count=50',
    'candidate_module_count=11, audited_declaration_count=48')
replace("len({r['module'] for r in research}) == 79", "len({r['module'] for r in research}) == 80")
old_counter = dict(sorted(Counter(row['artifact_label'] for row in original['accepted_research_modules']).items()))
new_counter = dict(sorted(Counter(row['artifact_label'] for row in p['accepted_research_modules']).items()))
replace("Counter(r['artifact_label'] for r in research) == " + repr(old_counter),
    "Counter(r['artifact_label'] for r in research) == " + repr(new_counter))
replace('len(set(accepted_names)) == 183', 'len(set(accepted_names)) == 184')
replace('accepted_research_dependency_count=79', 'accepted_research_dependency_count=80')
for key in ['proof_module_compilations', 'mathematical_module_replays', 'imported_audit_compilations']:
    replace("['" + key + "'] == 12", "['" + key + "'] == 11")
replace("['native_processes_started'] == 36, 'all36 newly requested native stages completed'",
    "['native_processes_started'] == 33, 'all33 still-pending native stages completed'")
replace('all90 accepted research, phase, guard and fourteenth objects unchanged',
    'all91 accepted research, phase, guard and fourteenth objects unchanged')
replace("status='SHARP_WIDTH_CONTROL_AND_SAVED_CORE_GATES_PASSED'",
    "status='SHARP_REMAINING_WIDTH_CONTROL_GATES_PASSED'")
s = s.replace('twelve reviewed', 'eleven remaining').replace('twelve-module', 'eleven-module')
s = s.replace('twelve still-pending', 'eleven still-pending')
s = s.replace('exact50 public endpoints', 'exact48 public endpoints')
s = s.replace('exact79 accepted research dependencies', 'exact80 accepted research dependencies')
s = s.replace('79 research', '80 research')
ast.parse(s)
(G / 'runner.py').write_text(s)
diff((F / 'runner.py').read_text(), s, 'runner.py')

# Derive the exact required source graph without restoring any old object.
research = p['accepted_research_modules'] + p['accepted_phase_modules'] + [p['accepted_sharp_guard_module']] + p['accepted_fourteenth_prefix_modules']
sources = {row['module']: (G / row['source_file']).read_text() for row in p['modules'] + research}
dependencies = {row['module']: row for row in p['dependencies']}
seen, stack = set(), [row['module'] for row in p['modules']]
while stack:
    module = stack.pop()
    if module in seen:
        continue
    if module in sources:
        imps = re.findall(r'^import\s+([^\s]+)', sources[module], re.M)
    elif module in dependencies:
        imps = dependencies[module]['imports']
    else:
        assert module in ['Std', 'Lean', 'Init'] or module.startswith(('Std.', 'Lean.', 'Init.')), module
        continue
    seen.add(module)
    stack.extend(imps)
assert seen == set(sources) | set(dependencies) and len(seen) == 195
closure = dict(status='EXACT_SOURCE_CLOSURE_DERIVED_NO_NATIVE', total_module_count=195,
    fresh_modules=11, prerequisite_modules=184, p196=93, research=80, phase=7, guard=1, early_fourteenth=3,
    modules=sorted(seen), native_processes=0, object_restorations=0)
save(B / 'preparation/derived_dependency_closure.json', closure)
p['source_closure_derived'] = dict(external_module_count=184,
    source_only_derivation_sha256=sha((B / 'preparation/derived_dependency_closure.json').read_bytes()),
    original_sharp_pins_sha256=sha((A / 'evidence/pins.json').read_bytes()))
p['prepared_files'] = {path.relative_to(G).as_posix(): sha(path.read_bytes()) for path in sorted(G.rglob('*'))
    if path.is_file() and path.relative_to(G).as_posix() != 'pins.json' and '__pycache__' not in path.parts}
save(G / 'pins.json', p)
for name in ['root_acceptance_review.json', 'root_acceptance_review.py', 'evidence_review.json',
             'publication_readback.json', 'accepted_tuples.json']:
    shutil.copyfile(A / name, CI / ('original_sharp_' + name))
save(CI / 'source_delta_receipt.json', dict(status='HELD_SELECTIVE11_CONTROLLER_PREPARED_NATIVE_PENDING',
    modules=11, endpoints=48, expected_fresh_native_processes=33,
    accepted_closure=[93, 80, 7, 1, 3], unchanged_runtime_caps=True,
    runner_sha256=sha((G / 'runner.py').read_bytes()),
    accepted_research_sha256=sha((G / 'accepted_research.py').read_bytes()),
    sharp_context_sha256=sha((G / 'sharp_context.py').read_bytes()),
    sharp_continuation_sha256=sha((G / 'sharp_continuation.py').read_bytes()),
    pins_sha256=sha((G / 'pins.json').read_bytes()), prepared_files=len(p['prepared_files']),
    previous_publication='90fb3a7d65be0bb615cf833ae3976d6fc9201976',
    sources_changed=list(repairs), all_full_type_audits_unchanged=True,
    native_processes=0, accepted_native_stages_repeated=0, ref_mutations=0))
print((CI / 'source_delta_receipt.json').read_text())
