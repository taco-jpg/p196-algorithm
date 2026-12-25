"""Prepare the seven remaining targets from the genuine failed v5 artifact."""
from pathlib import Path
from collections import Counter
import argparse, ast, difflib, hashlib, json, shutil
ap = argparse.ArgumentParser()
ap.add_argument('--repair', required=True)
a = ap.parse_args()
W = Path('/workspace/scratch/4b38b451f007')
BASE = W / 'nonfull_b_fourteenth_center_continuation_v6'
GATE, CI = BASE / 'gate', BASE / 'ci'
ACTUAL = W / 'nonfull_b_fourteenth_remaining_run51700223923'
FROZEN = ACTUAL / 'evidence/frozen_packet'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
def span(text, name):
    node = next(n for n in ast.walk(ast.parse(text)) if isinstance(n, ast.FunctionDef) and n.name == name)
    lines = text.splitlines(keepends=True)
    return sum(map(len, lines[:node.lineno-1])), sum(map(len, lines[:node.end_lineno]))
def diff(old, new, name):
    (CI / (name + '.diff')).write_text(''.join(difflib.unified_diff(old.splitlines(keepends=True), new.splitlines(keepends=True), fromfile='actual_v5/' + name, tofile='center_v6/' + name)))
CI.mkdir(parents=True, exist_ok=True)
assert not (GATE / 'pins.json').exists(), 'preserve earlier frozen packets'
original = json.loads((ACTUAL / 'evidence/pins.json').read_text())
accepted = json.loads((ACTUAL / 'accepted_tuples.json').read_text())
assert len(accepted['modules']) == 3
assert accepted['artifact_pin']['receipt_sha256'] == '24aa7ad3077785efbc4630eda0122b3b4ac58be36c1e5e5e0dcab571a52a3ce2'
p = json.loads(json.dumps(original))
for name, expected in original['prepared_files'].items():
    raw = (FROZEN / name).read_bytes(); assert sha(raw) == expected
    target = GATE / name; target.parent.mkdir(parents=True, exist_ok=True); target.write_bytes(raw)
p['modules'] = p['modules'][3:]
p['module_count'] = 7
p['schema'] = 'p196-r13-fourteenth-center-continuation-v6'
p['workflow_file'] = 'serotine13-fourteenth-center-continuation-v6.yml'
p['prior_source_checkpoint'] = '3ddbe2b90cf0ee2d04f949178292e2eb882b86f2'
p['preparation_hold'] = True
unused_names = {'P196Research13.BThirteenthCenterSearchSpec', 'P196Research13.BThirteenthPrefixDefs'}
p['accepted_research_modules'] = [row for row in original['accepted_research_modules'] if row['module'] not in unused_names]
assert len(p['accepted_research_modules']) == 73
old_target = original['modules'][3]
before = (FROZEN / old_target['source_file']).read_bytes()
after = Path(a.repair).resolve().read_bytes()
assert sha(before) == '2f34cdf10b71a78acd0f44eb94452ea321b9a012e7bc52f012df95b903bad3c3'
assert sha(after) == '1568bb328b16f9c2707f59d1cc841cc2af8cef2b2763f35218a233fa4d8c9656'
(GATE / old_target['source_file']).write_bytes(after)
p['modules'][0].update(source_bytes=len(after), source_sha256=sha(after))
prior = dict(artifact_pin=accepted['artifact_pin'], files={}, original_aggregate_status='FAILED', original_accepted_modules=3, original_accepted_endpoints=8, original_native_processes=10,
    newly_completed_but_unneeded=[row['module'] for row in accepted['modules']],
    unused_prior_research_tuples=[row for row in original['accepted_research_modules'] if row['module'] in unused_names],
    source_repair=dict(classification='observed_bool_conjunction_precedence_error', original_source_sha256=sha(before), repaired_source_sha256=sha(after), repaired_source_bytes=len(after)))
names = ['receipt.json', 'pins.json', 'frozen_packet/runner.py', 'logs/03_P196Research13.BThirteenthComplementaryCenterSpec_compile.log', 'frozen_packet/' + old_target['source_file']]
names += ['logs/' + step['label'] + '.log' for row in accepted['modules'] for step in row['original_steps']]
assert len(names) == len(set(names)) == 14
for name in names:
    raw = (ACTUAL / 'evidence' / name).read_bytes(); relative = 'prior_center_failure/' + name
    out = GATE / relative; out.parent.mkdir(parents=True, exist_ok=True); out.write_bytes(raw)
    prior['files'][name] = dict(path=relative, bytes=len(raw), sha256=sha(raw))
p['prior_center_failure'] = prior
p['scope'] = dict(new_modules=7, new_public_endpoints=13, full_type_imported_examples=13, accepted_p196_modules=93, accepted_research_modules=73,
    accepted_phase_original_modules=7, accepted_sharp_guard_modules=1, accepted_fourteenth_prefix_modules=3, accepted_native_stages_repeated=0,
    newly_completed_but_unneeded=3, omitted_unneeded_prior_research=2, fresh_mathematical_compilations=7, fresh_official_replays=7, fresh_imported_audits=7, fresh_native_processes=21, p196_proved_or_disproved=False)
p['source_closure_derived'] = dict(external_module_count=177,
    source_only_derivation_sha256=sha((BASE/'preparation/derived_dependency_closure.json').read_bytes()),
    original_exact_source_pin_sha256=sha((ACTUAL/'evidence/pins.json').read_bytes()))

s = (FROZEN / 'accepted_research.py').read_text()
assert s.count("== 75, 'exact75 accepted research objects'") == 1
assert s.count("['prior_compilations_reused'] = 75") == 1
s = s.replace("== 75, 'exact75 accepted research objects'", "== 73, 'exact73 accepted research objects'")
s = s.replace("['prior_compilations_reused'] = 75", "['prior_compilations_reused'] = 73")
(GATE / 'accepted_research.py').write_text(s)
diff((FROZEN / 'accepted_research.py').read_text(), s, 'accepted_research.py')
s = (FROZEN / 'memory_continuation.py').read_text()
lo, hi = span(s, 'check_prior_memory_failure'); body = s[lo:hi]
body = body.replace('    def check_prior_memory_failure(self):\n', '    def check_prior_memory_failure(self):\n        reference = self.center_original_pins\n', 1)
body = body.replace('self.p[', 'reference[')
assert body.count("self.source_file(old_target['source_file']).read_bytes()") == 1
body = body.replace("self.source_file(old_target['source_file']).read_bytes()", "self.center_reference_source(old_target['source_file'])", 1)
s = s[:lo] + body + s[hi:]
lo, hi = span(s, 'control_reference_source'); body = s[lo:hi]
assert body.count('self.source_file(relative).read_bytes()') == 1
body = body.replace('self.source_file(relative).read_bytes()', 'self.center_reference_source(relative)', 1)
s = s[:lo] + body + s[hi:]
ast.parse(s)
(GATE / 'memory_continuation.py').write_text(s)
diff((FROZEN / 'memory_continuation.py').read_text(), s, 'memory_continuation.py')
shutil.copyfile(BASE / 'preparation/center_continuation.py', GATE / 'center_continuation.py')
s = (FROZEN / 'runner.py').read_text()
def replace(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new, 1)
replace('from memory_continuation import MemoryContinuation', 'from memory_continuation import MemoryContinuation\nfrom center_continuation import CenterContinuation')
replace('AcceptedFourteenthPrefixes, MemoryContinuation):', 'AcceptedFourteenthPrefixes, MemoryContinuation, CenterContinuation):')
replace("'p196-r13-fourteenth-remaining-v5'", "'p196-r13-fourteenth-center-continuation-v6'")
replace("'serotine13-fourteenth-remaining-v5.yml'", "'serotine13-fourteenth-center-continuation-v6.yml'")
replace('        self.check_prior_memory_failure()', '        self.check_prior_center_failure()\n        self.check_prior_memory_failure()')
lo = s.index('MODULES = '); hi = s.index('\nALLOWED =', lo)
s = s[:lo] + 'MODULES = ' + repr([row['module'] for row in p['modules']]) + '\nNAMESPACES = ' + repr({row['module']:row['namespace'] for row in p['modules']}) + s[hi:]
s = s.replace("self.p['module_count'] == 10", "self.p['module_count'] == 7")
s = s.replace('len(audited) == 21', 'len(audited) == 13')
s = s.replace('candidate_module_count=10, audited_declaration_count=21', 'candidate_module_count=7, audited_declaration_count=13')
s = s.replace("len({r['module'] for r in research}) == 75", "len({r['module'] for r in research}) == 73")
old_counter = dict(sorted(Counter(row['artifact_label'] for row in original['accepted_research_modules']).items()))
new_counter = dict(sorted(Counter(row['artifact_label'] for row in p['accepted_research_modules']).items()))
replace("Counter(r['artifact_label'] for r in research) == " + repr(old_counter), "Counter(r['artifact_label'] for r in research) == " + repr(new_counter))
s = s.replace('len(set(accepted_names)) == 179', 'len(set(accepted_names)) == 177')
s = s.replace('accepted_research_dependency_count=75', 'accepted_research_dependency_count=73')
for key in ['proof_module_compilations', 'mathematical_module_replays', 'imported_audit_compilations']:
    s = s.replace("['" + key + "'] == 10", "['" + key + "'] == 7")
s = s.replace("['native_processes_started'] == 30, 'all30 still-pending native stages completed'", "['native_processes_started'] == 21, 'all21 still-pending native stages completed'")
s = s.replace('all86 accepted research, phase, guard and fourteenth objects unchanged', 'all84 accepted research, phase, guard and fourteenth objects unchanged')
s = s.replace('ten remaining', 'seven remaining').replace('ten-module', 'seven-module')
s = s.replace('eighteen still-pending', 'seven still-pending')
s = s.replace('exact21 public endpoints', 'exact13 public endpoints')
s = s.replace('exact75 accepted research dependencies', 'exact73 accepted research dependencies')
s = s.replace('75 research', '73 research')
ast.parse(s)
(GATE / 'runner.py').write_text(s)
diff((FROZEN / 'runner.py').read_text(), s, 'runner.py')
p['prepared_files'] = {f.relative_to(GATE).as_posix():sha(f.read_bytes()) for f in sorted(GATE.rglob('*'))
    if f.is_file() and f.relative_to(GATE).as_posix() != 'pins.json' and '__pycache__' not in f.parts}
save(GATE / 'pins.json', p)
for file in ACTUAL.glob('root*review*'):
    if file.is_file(): shutil.copyfile(file, CI / ('original_' + file.name))
for name in ['accepted_tuples.json', 'evidence_review.json', 'publication_readback.json']:
    shutil.copyfile(ACTUAL / name, CI / ('original_' + name))
shutil.copyfile(Path(a.repair).resolve(), CI / 'reviewed_repair_source.lean.txt')
save(CI / 'source_delta_receipt.json', dict(status='HELD_REMAINING7_CONTROLLER_PREPARED_NATIVE_PENDING',
    modules=7, endpoints=13, expected_fresh_native_processes=21,
    accepted_closure=[93,73,7,1,3], complete_original_accepted_modules_preserved=3,
    unneeded_completed_objects_restored=0, unchanged_runtime_caps=True,
    runner_sha256=sha((GATE/'runner.py').read_bytes()),
    accepted_research_sha256=sha((GATE/'accepted_research.py').read_bytes()),
    accepted_fourteenth_prefixes_sha256=sha((GATE/'accepted_fourteenth_prefixes.py').read_bytes()),
    memory_continuation_sha256=sha((GATE/'memory_continuation.py').read_bytes()),
    center_continuation_sha256=sha((GATE/'center_continuation.py').read_bytes()),
    pins_sha256=sha((GATE/'pins.json').read_bytes()), prepared_files=len(p['prepared_files']),
    native_processes=0, ref_mutations=0))
print((CI / 'source_delta_receipt.json').read_text())
