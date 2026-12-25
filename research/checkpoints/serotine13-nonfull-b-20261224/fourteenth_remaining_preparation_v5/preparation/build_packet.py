from pathlib import Path
from collections import Counter
import argparse, ast, difflib, hashlib, json, shutil

ap = argparse.ArgumentParser()
ap.add_argument('--repair', required=True)
a = ap.parse_args()
R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_fourteenth_remaining_v5'
GATE, CI = BASE / 'gate', BASE / 'ci'
ACTUAL = R / 'nonfull_b_fourteenth_control_run51696656971'
FROZEN = ACTUAL / 'evidence/frozen_packet'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
def span(text, name):
    node = next(n for n in ast.walk(ast.parse(text))
                if isinstance(n, ast.FunctionDef) and n.name == name)
    lines = text.splitlines(keepends=True)
    return sum(map(len, lines[:node.lineno-1])), sum(map(len, lines[:node.end_lineno]))
def diff(old, new, name):
    (CI / (name + '.diff')).write_text(''.join(difflib.unified_diff(
        old.splitlines(keepends=True), new.splitlines(keepends=True),
        fromfile='actual_v4/' + name, tofile='remaining_v5/' + name)))

CI.mkdir(parents=True, exist_ok=True)
assert not (GATE / 'pins.json').exists(), 'preserve earlier prepared packets'
original = json.loads((ACTUAL / 'evidence/pins.json').read_text())
accepted = json.loads((ACTUAL / 'accepted_tuples.json').read_text())
assert len(accepted['modules']) == 8
p = json.loads(json.dumps(original))
for name, expected in original['prepared_files'].items():
    raw = (FROZEN / name).read_bytes(); assert sha(raw) == expected
    target = GATE / name; target.parent.mkdir(parents=True, exist_ok=True); target.write_bytes(raw)
p['modules'] = p['modules'][8:]
p['module_count'] = 10
p['schema'] = 'p196-r13-fourteenth-remaining-v5'
p['workflow_file'] = 'serotine13-fourteenth-remaining-v5.yml'
p['prior_source_checkpoint'] = '71b2a4d5dc99747007f6b9b2cdd7fe850d1d1b79'
p['preparation_hold'] = True
p['accepted_research_artifacts']['accepted_fourteenth_completed'] = accepted['artifact_pin']
for target, verified in zip(original['modules'][1:8], accepted['modules'][1:8]):
    assert target['module'] == verified['module']
    source_name = 'accepted_research_sources/' + target['module'].replace('.', '/') + '.lean.txt'
    audit_name = 'accepted_research_audits/' + target['module'] + '.ImportedAudit.lean.txt'
    for source, dest in [(target['source_file'], source_name), (target['audit_file'], audit_name)]:
        out = GATE / dest; out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes((FROZEN / source).read_bytes())
    row = {key: verified[key] for key in ['module', 'module_status', 'object_bytes', 'object_sha256',
        'object_file_in_artifact', 'source_file_in_artifact', 'source_bytes', 'source_sha256',
        'audited_endpoints']}
    row.update(artifact_label='accepted_fourteenth_completed', source_file=source_name,
        full_type_audit=dict(schema='original-full-type-audit-v1', file=audit_name,
            bytes=target['audit_bytes'], sha256=target['audit_sha256'],
            typed_examples=target['typed_examples']))
    p['accepted_research_modules'].append(row)
assert len(p['accepted_research_modules']) == 75

old_target = original['modules'][8]
before = (FROZEN / old_target['source_file']).read_bytes()
after = Path(a.repair).resolve().read_bytes()
assert before != after
(GATE / old_target['source_file']).write_bytes(after)
p['modules'][0].update(source_bytes=len(after), source_sha256=sha(after))
prior = dict(files={}, original_aggregate_status='FAILED', original_accepted_modules=8,
    original_accepted_endpoints=14, original_native_processes=25,
    source_repair=dict(classification='observed_module_memory_failure_declaration_unknown',
        original_source_sha256=sha(before), repaired_source_sha256=sha(after),
        repaired_source_bytes=len(after)))
names = ['receipt.json', 'pins.json', 'frozen_packet/runner.py',
    'logs/08_P196Research13.BFourteenthComplementaryGrowthPrefix_compile.log',
    'frozen_packet/' + old_target['source_file']]
for name in names:
    raw = (ACTUAL / 'evidence' / name).read_bytes()
    relative = 'prior_memory_failure/' + name
    out = GATE / relative; out.parent.mkdir(parents=True, exist_ok=True); out.write_bytes(raw)
    prior['files'][name] = dict(path=relative, bytes=len(raw), sha256=sha(raw))
p['prior_memory_failure'] = prior
p['scope'] = dict(new_modules=10, new_public_endpoints=21, full_type_imported_examples=21,
    accepted_p196_modules=93, accepted_research_modules=75,
    accepted_phase_original_modules=7, accepted_sharp_guard_modules=1,
    accepted_fourteenth_prefix_modules=3, accepted_native_stages_repeated=0,
    newly_accepted_research_selected=7, newly_accepted_but_unneeded=1,
    fresh_mathematical_compilations=10, fresh_official_replays=10,
    fresh_imported_audits=10, fresh_native_processes=30, p196_proved_or_disproved=False)
p['source_closure_derived'] = dict(external_module_count=179,
    source_only_derivation_sha256=sha((BASE / 'preparation/derived_dependency_closure.json').read_bytes()),
    original_exact_source_pin_sha256=sha((ACTUAL / 'evidence/pins.json').read_bytes()))

s = (FROZEN / 'accepted_research.py').read_text()
assert s.count("== 68, 'exact68 accepted research objects'") == 1
assert s.count("['prior_compilations_reused'] = 68") == 1
s = s.replace("== 68, 'exact68 accepted research objects'", "== 75, 'exact75 accepted research objects'")
s = s.replace("['prior_compilations_reused'] = 68", "['prior_compilations_reused'] = 75")
(GATE / 'accepted_research.py').write_text(s)
diff((FROZEN / 'accepted_research.py').read_text(), s, 'accepted_research.py')

s = (FROZEN / 'accepted_fourteenth_prefixes.py').read_text()
lo, hi = span(s, 'check_prior_control_failure')
body = s[lo:hi]
body = body.replace('    def check_prior_control_failure(self):\n',
    '    def check_prior_control_failure(self):\n        reference = self.memory_original_pins\n', 1)
body = body.replace('self.p[', 'reference[')
assert body.count("self.source_file(old['source_file']).read_bytes()") == 1
body = body.replace("self.source_file(old['source_file']).read_bytes()",
                    "self.control_reference_source(old['source_file'])", 1)
s = s[:lo] + body + s[hi:]
ast.parse(s)
(GATE / 'accepted_fourteenth_prefixes.py').write_text(s)
diff((FROZEN / 'accepted_fourteenth_prefixes.py').read_text(), s, 'accepted_fourteenth_prefixes.py')
shutil.copyfile(BASE / 'preparation/memory_continuation.py', GATE / 'memory_continuation.py')

s = (FROZEN / 'runner.py').read_text()
def replace(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new, 1)
replace('from accepted_fourteenth_prefixes import AcceptedFourteenthPrefixes, ACCEPTED_PREFIX_MODULES',
    'from accepted_fourteenth_prefixes import AcceptedFourteenthPrefixes, ACCEPTED_PREFIX_MODULES\nfrom memory_continuation import MemoryContinuation')
replace('AcceptedPhase, AcceptedFourteenthPrefixes):', 'AcceptedPhase, AcceptedFourteenthPrefixes, MemoryContinuation):')
replace("'p196-r13-fourteenth-control-continuation-v4'", "'p196-r13-fourteenth-remaining-v5'")
replace("'serotine13-fourteenth-control-continuation.yml'", "'serotine13-fourteenth-remaining-v5.yml'")
replace('        self.check_prior_control_failure()',
        '        self.check_prior_memory_failure()\n        self.check_prior_control_failure()')
lo = s.index('MODULES = '); hi = s.index('\nALLOWED =', lo)
s = s[:lo] + 'MODULES = ' + repr([row['module'] for row in p['modules']]) + '\nNAMESPACES = ' + repr({row['module']:row['namespace'] for row in p['modules']}) + s[hi:]
s = s.replace("self.p['module_count'] == 18", "self.p['module_count'] == 10")
s = s.replace('len(audited) == 35', 'len(audited) == 21')
s = s.replace('candidate_module_count=18, audited_declaration_count=35',
              'candidate_module_count=10, audited_declaration_count=21')
s = s.replace("len({r['module'] for r in research}) == 68", "len({r['module'] for r in research}) == 75")
old_counter = dict(sorted(Counter(row['artifact_label'] for row in original['accepted_research_modules']).items()))
new_counter = dict(sorted(Counter(row['artifact_label'] for row in p['accepted_research_modules']).items()))
replace("Counter(r['artifact_label'] for r in research) == " + repr(old_counter),
        "Counter(r['artifact_label'] for r in research) == " + repr(new_counter))
s = s.replace('len(set(accepted_names)) == 172', 'len(set(accepted_names)) == 179')
s = s.replace('accepted_research_dependency_count=68', 'accepted_research_dependency_count=75')
for key in ['proof_module_compilations', 'mathematical_module_replays', 'imported_audit_compilations']:
    s = s.replace("['" + key + "'] == 18", "['" + key + "'] == 10")
s = s.replace("['native_processes_started'] == 54, 'all54 still-pending native stages completed'",
              "['native_processes_started'] == 30, 'all30 still-pending native stages completed'")
s = s.replace('all79 accepted research, phase, guard and fourteenth objects unchanged',
              'all86 accepted research, phase, guard and fourteenth objects unchanged')
s = s.replace('eighteen remaining', 'ten remaining').replace('eighteen-module', 'ten-module')
s = s.replace('exact35 public endpoints', 'exact21 public endpoints')
s = s.replace('exact68 accepted research dependencies', 'exact75 accepted research dependencies')
s = s.replace('68 research', '75 research')
s = s.replace('selected seven new accepted inputs', 'selected seven additional genuinely completed inputs')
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
save(CI / 'source_delta_receipt.json', dict(status='HELD_REMAINING10_CONTROLLER_PREPARED_NATIVE_PENDING',
    modules=10, endpoints=21, expected_fresh_native_processes=30,
    accepted_closure=[93,75,7,1,3], required_new_accepted_modules=7,
    complete_original_accepted_modules_preserved=8, unchanged_runtime_caps=True,
    runner_sha256=sha((GATE/'runner.py').read_bytes()),
    accepted_research_sha256=sha((GATE/'accepted_research.py').read_bytes()),
    accepted_fourteenth_prefixes_sha256=sha((GATE/'accepted_fourteenth_prefixes.py').read_bytes()),
    memory_continuation_sha256=sha((GATE/'memory_continuation.py').read_bytes()),
    pins_sha256=sha((GATE/'pins.json').read_bytes()), prepared_files=len(p['prepared_files']),
    native_processes=0, ref_mutations=0))
print((CI / 'source_delta_receipt.json').read_text())
