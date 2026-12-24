#!/usr/bin/env python3
"""Prepare the final one-target route. No native proof process or network call."""
from pathlib import Path
import ast
import copy
import difflib
import hashlib
import json
import shutil

ROOT = Path(__file__).resolve().parents[1]
CI = Path(__file__).resolve().parent
G = ROOT / 'nonfull_b_middle_value_hosted_retry_v6'
BASE = Path('/tmp/p196-r13-history-continuation-release-v2/gate')
OLD = ROOT / 'nonfull_b_middle_value_hosted_retry_v5'
E = ROOT / 'nonfull_b_middle_value_run51662260380/evidence'
G.mkdir(exist_ok=True)

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def write(rel, data):
    p = G / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(data if isinstance(data, bytes) else data.encode())
    return p

def save(rel, data):
    return write(rel, json.dumps(data, indent=2, sort_keys=True) + '\n')

base = (BASE / 'runner.py').read_text()
assert sha(BASE / 'runner.py') == 'c5ff6a95afb2d30ac251100ade96cd508cbb72060141f27905d5cf4c0a5a2fb8'
s = base
replacements = [
    ('Verify the three remaining actual-history consumers using44 accepted research objects.',
     'Verify the final actual196 padded-middle contract using two accepted research objects.'),
    ("MODULES = ['P196Research13.' + name for name in [\n    'BEightPrefixActual', 'BDeltaOneEighthClock', 'BDeltaOneNinthClock']]\nNAMESPACES = {module: ('P196Research13.BEightPrefix' if module == 'P196Research13.BEightPrefixActual' else module)\n              for module in MODULES}",
     "MODULES = ['P196Research13.BMiddleActual']\nNAMESPACES = {module: module for module in MODULES}"),
    ('p196-r13-delta-one-history-consumers-continuation-v2', 'p196-r13-middle-actual-final-v6'),
    ('fixed three-consumer continuation schema', 'fixed final-one-consumer continuation schema'),
    ("self.p['module_count'] == 3", "self.p['module_count'] == 1"),
    ('exact three remaining consumers in dependency order', 'only the final actual middle contract'),
    ('serotine13-delta-one-history-continuation.yml', 'serotine13-middle-value-independent.yml'),
    ('same coordinated ref and distinct consumer workflow', 'same coordinated ref and original middle workflow'),
    ('only three remaining mathematical targets', 'only one remaining mathematical target'),
    ("len(audited) == 4, 'exact four remaining public consumer endpoints'", "len(audited) == 1, 'the exact remaining public endpoint'"),
    ("len({r['module'] for r in deps}) == 91", "len({r['module'] for r in deps}) == 78"),
    ('exact91 accepted P196 dependencies', 'exact78 accepted P196 dependencies'),
    ("{'A6 original ledger': 28,\n            'Gate12 original accepted report; exact source/object key reused': 61,\n            'Gate5 original fresh replay report and exact official ledger': 2}",
     "{'A6 original ledger': 26,\n            'Gate12 original accepted report; exact source/object key reused': 52}"),
    ("len({r['module'] for r in research}) == 44", "len({r['module'] for r in research}) == 2"),
    ('exact44 accepted research dependencies', 'exact two accepted research dependencies'),
    ("'accepted_history_core': 39, 'accepted_prefix_core': 4, 'accepted_earlier_history': 1", "'accepted_fullword': 1, 'accepted_middle_projection': 1"),
    ('complete39, passed4 prefix subresults, and passed EarlierClock only', 'only accepted FullWord and accepted MiddleProjection'),
    ('self.report.update(candidate_module_count=3, audited_declaration_count=4,\n            accepted_research_dependency_count=44', 'self.report.update(candidate_module_count=1, audited_declaration_count=1,\n            accepted_research_dependency_count=2'),
    ('exact complete closure: three new,91 accepted P196,44 accepted research', 'exact closure: one new,78 accepted P196,two accepted research'),
    ("self.report['proof_module_compilations'] == 3", "self.report['proof_module_compilations'] == 1"),
    ("self.report['mathematical_module_replays'] == 3", "self.report['mathematical_module_replays'] == 1"),
    ("self.report['imported_audit_compilations'] == 3", "self.report['imported_audit_compilations'] == 1"),
    ("self.report['native_processes_started'] == 9, 'all9 remaining native stages completed'", "self.report['native_processes_started'] == 3 and\n                self.report['prior_compilations_reused'] == 2, 'only three new native stages; two accepted imports reused'"),
    ('all44 accepted research objects unchanged', 'both accepted research objects unchanged'),
    ('ACTUAL196_DELTA_ONE_NINTH_HISTORY_GATES_PASSED', 'ACTUAL196_PADDED_MIDDLE_CONTRACT_GATES_PASSED'),
    ('complete_certificate_verified=False, history_consumers_verified=True,', 'complete_certificate_verified=False, actual196_middle_contract_verified=True,'),
    ('dependent_actual196_history_verified=True, p196_proved_or_disproved=False', 'accepted_exact_value_stages_repeated=0, p196_proved_or_disproved=False'),
]
for old, new in replacements:
    assert s.count(old) == 1, (old, s.count(old))
    s = s.replace(old, new)
s = s.replace('        self.check_closure(use_restored=False)\n', '        self.check_closure(use_restored=False)\n        self.check_latest_failure()\n', 1)
old_dedup = """        if previous:
            raise Hold('Prior execution exists; preserve and reuse any passed stages in an explicitly reviewed continuation')
"""
new_dedup = """        known = {r['run_id']: r for r in self.p['superseded_runs']}
        if len(previous) != 4 or {r['id'] for r in previous} != set(known):
            raise Hold('Unknown or additional execution requires a reviewed stage-preserving continuation')
        for run in previous:
            pin = known[run['id']]
            require(run['status'] == 'completed' and run['conclusion'] == 'failure' and
                    run['head_sha'] == pin['source_commit'] and run['run_attempt'] == 1,
                    'only four exact completed original middle failures are superseded')
"""
assert s.count(old_dedup) == 1
s = s.replace(old_dedup, new_dedup)
methods = '''    def check_latest_failure(self):
        pin = self.p['latest_failed_gate']
        require(pin['run_id'] == 51662260380 and pin['artifact_id'] == 17798782439 and
                pin['source_commit'] == '647967ad8ad10ddb6d415e3f2d96103f3941818a' and
                pin['expected_conclusion'] == 'failure' and pin['run_attempt'] == 1,
                'exact original final-wrapper failure')
        evidence = {}
        for name, row in pin['files'].items():
            data = self.source_file(row['packet_file']).read_bytes()
            require(len(data) == row['bytes'] and digest(data) == row['sha256'],
                    'genuine retained final-failure evidence: ' + name)
            evidence[name] = data
        report, old_pins = json.loads(evidence['receipt']), json.loads(evidence['pins'])
        require(report['status'] == 'FAILED' and report['workflow_run'] == str(pin['run_id']) and
                report['workflow_commit'] == pin['source_commit'] and report['workflow_attempt'] == '1' and
                report['pins_sha256'] == digest(evidence['pins']) and
                report['runner_sha256'] == digest(evidence['runner']), 'genuine original executed inputs')
        require(report['native_processes_started'] == 7 and len(report['steps']) == 7 and
                report['proof_module_compilations'] == report['mathematical_module_replays'] ==
                report['imported_audit_compilations'] == 2 and
                report['all_requested_module_gates_passed'] is False and
                report['accepted_fullword_native_stages_repeated'] == 0,
                'retain two accepted subresults and the failed aggregate')
        require([r['module'] for r in report['modules']] == [
                'P196Research13.BDeltaOneExactValue', 'P196Research13.BMiddleProjection', MODULES[0]] and
                all(r['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' for r in report['modules'][:2]),
                'the two completed modules are excluded from all new native stages')
        failed = report['steps'][-1]
        require(failed['label'] == '02_' + MODULES[0] + '_compile' and failed['exit'] == 1 and
                failed['status'] == 'FAILED' and not failed['wall_timeout'] and
                failed['log_sha256'] == digest(evidence['compile_log']) and
                report['modules'][-1]['status'] == 'STARTING' and
                report['modules'][-1]['source_sha256'] == digest(evidence['source']),
                'the final wrapper has no accepted object')
        require("unexpected identifier; expected '}'" in evidence['compile_log'].decode(),
                'the observed record parser diagnostic')
        for key in ['runtime', 'dependencies', 'accepted_A6', 'accepted_Gate12', 'accepted_Gate5',
                    'resource_limits', 'toolchain', 'allowed_axioms', 'scope', 'claims',
                    'workflow_file', 'workflow_ref']:
            require(self.p[key] == old_pins[key], 'unchanged original contract: ' + key)
        old_target = dict(old_pins['modules'][-1])
        old_target.update(source_sha256=self.p['modules'][0]['source_sha256'],
                          source_bytes=self.p['modules'][0]['source_bytes'])
        require(old_target == self.p['modules'][0], 'same final theorem, imports and public audit')
        old = evidence['source'].decode()
        before = """  refine ⟨{ source := e, canonical_source := he, full_carry := hce,
    source_prefix := hS, full_join := hcols, left_boundary := hleft,
    right_boundary := hright', middle_carry := hcore, middle_width := hwidth,
    same_middle_input := ?_, middle_join := ?_ }⟩"""
        after = """  refine ⟨{
    source := e
    canonical_source := he
    full_carry := hce
    source_prefix := hS
    full_join := hcols
    left_boundary := hleft
    right_boundary := hright'
    middle_carry := hcore
    middle_width := hwidth
    same_middle_input := ?_
    middle_join := ?_
  }⟩"""
        require(old.count(before) == 1 and self.sources[MODULES[0]] == old.replace(before, after),
                'only align the eleven existing record fields; all proof terms stay unchanged')
        accepted_pin = self.p['accepted_research_artifacts']['accepted_middle_projection']
        require(all(accepted_pin[k] == pin[k] for k in ['run_id', 'artifact_id', 'source_commit',
                'zip_sha256', 'run_attempt', 'expected_conclusion']) and
                accepted_pin['receipt_sha256'] == digest(evidence['receipt']) and
                accepted_pin['pins_sha256'] == digest(evidence['pins']) and
                accepted_pin['runner_sha256'] == digest(evidence['runner']),
                'accepted projection and failed wrapper share the exact original artifact')
        self.report['latest_failure_binding'] = {'run_id': pin['run_id'],
            'source_commit': pin['source_commit'], 'artifact_id': pin['artifact_id'],
            'zip_sha256': pin['zip_sha256'], 'original_aggregate_status': 'FAILED',
            'accepted_target_modules': 2, 'accepted_native_stages': 6,
            'failed_target': MODULES[0], 'successful_native_stages_repeated': 0,
            'receipt_sha256': digest(evidence['receipt']), 'artifact_download_verified': False}

    def restore_accepted_research(self):
        AcceptedResearch.restore_accepted_research(self)
        label = 'accepted_middle_projection'
        path = Path(self.local[label]).resolve() if self.identity_only else self.work / (label + '.zip')
        with self.open_zip(path) as archive:
            for name, row in self.p['latest_failed_gate']['files'].items():
                require(archive.read(row['artifact_path']) == self.source_file(row['packet_file']).read_bytes(),
                        'last failure bytes equal the original downloaded archive: ' + name)
        self.report['latest_failure_binding']['artifact_download_verified'] = True
        self.save()

'''
s = s.replace('    @staticmethod\n    def parse_axioms_text', methods + '    @staticmethod\n    def parse_axioms_text', 1)
old_end = """        require(all(file_sha((self.object_root / Path(*r['module'].split('.'))).with_suffix('.olean')) ==
                r['object_sha256'] for r in self.p['accepted_research_modules']),
                'both accepted research objects unchanged')"""
new_end = """        require(all(file_sha((self.object_root / Path(*r['module'].split('.'))).with_suffix('.olean')) ==
                r['object_sha256'] and file_sha((self.object_root / Path(*r['module'].split('.'))).with_suffix('.lean')) ==
                r['source_sha256'] for r in self.p['accepted_research_modules']),
                'both accepted research sources and objects unchanged')"""
assert s.count(old_end) == 1
s = s.replace(old_end, new_end)
ast.parse(s)
write('runner.py', s)
helper = (BASE / 'accepted_research.py').read_text()
assert sha(BASE / 'accepted_research.py') == 'bbc3c226e3b5fa62450f7732e36ea4de83c5ecad795d7cf73ad3197dc8d86ad8'
helper = helper.replace("== 44, 'exact44 accepted research objects'", "== 2, 'exact two accepted research objects'")
helper = helper.replace("self.report['prior_compilations_reused'] = 44", "self.report['prior_compilations_reused'] = 2")
write('accepted_research.py', helper)
for name in ['accepted_objects.py', 'runtime_reuse.py']:
    assert (BASE / name).read_bytes() == (OLD / name).read_bytes()
    write(name, (OLD / name).read_bytes())

old = json.loads((OLD / 'pins.json').read_text())
p = copy.deepcopy(old)
for key in ['accepted_fullword', 'prior_failed_gate', 'earlier_failed_gate', 'latest_failed_gate']:
    p.pop(key, None)
p.update(schema='p196-r13-middle-actual-final-v6', preparation_hold=True,
         prior_source_checkpoint='647967ad8ad10ddb6d415e3f2d96103f3941818a', module_count=1)
row = copy.deepcopy(old['modules'][-1])
source = ROOT / 'p196_nonfull_b/lean/P196Research13/BMiddleActual.lean'
assert sha(source) == '318b662ffacd6ec80e5620960a2da22448ea38775a2bd18fa662d382369308fe'
write(row['source_file'], source.read_bytes())
row.update(source_sha256=sha(source), source_bytes=source.stat().st_size)
p['modules'] = [row]
write(row['audit_file'], (OLD / row['audit_file']).read_bytes())
p['superseded_runs'] = [{'run_id': q['run_id'], 'source_commit': q['source_commit'], 'run_attempt': 1,
                         'expected_conclusion': 'failure'} for q in
                        [old['earlier_failed_gate'], old['prior_failed_gate'], old['latest_failed_gate']]]
p['superseded_runs'].append({'run_id': 51662260380, 'source_commit': p['prior_source_checkpoint'],
                             'run_attempt': 1, 'expected_conclusion': 'failure'})
latest = {'run_id': 51662260380, 'source_commit': p['prior_source_checkpoint'], 'run_attempt': 1,
          'artifact_id': 17798782439, 'expected_conclusion': 'failure', 'zip_bytes': 2570857,
          'zip_sha256': 'b5526d0c7cfdc9827a10ddceaaf761a891e7f1901a50ff15b26b1f85f2705b0f'}
p['accepted_research_artifacts'] = {}
p['accepted_research_modules'] = []
for label, origin, spec, module in [
    ('accepted_fullword', E / 'original_candidate_evidence', old['prior_failed_gate'], 'P196Research13.BDeltaOneFullWord'),
    ('accepted_middle_projection', E, latest, 'P196Research13.BMiddleProjection')]:
    original_pins = json.loads((origin / 'pins.json').read_text())
    receipt = json.loads((origin / 'receipt.json').read_text())
    target = next(r for r in original_pins['modules'] if r['module'] == module)
    state = next(r for r in receipt['modules'] if r['module'] == module)
    artifact = {k: v for k, v in spec.items() if k != 'files'}
    artifact.update(aggregate_status=receipt['status'], receipt_sha256=sha(origin / 'receipt.json'),
                    pins_sha256=sha(origin / 'pins.json'), runner_sha256=sha(origin / 'frozen_packet/runner.py'))
    p['accepted_research_artifacts'][label] = artifact
    accepted = copy.deepcopy(target)
    accepted['compile_mode'] = 'reuse_completed_gates'
    accepted['artifact_label'] = label
    accepted['module_status'] = 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
    accepted['source_file_in_artifact'] = 'frozen_packet/' + target['source_file']
    accepted['source_file'] = 'accepted_sources/' + module.replace('.', '/') + '.lean.txt'
    accepted['object_file_in_artifact'] = 'candidate_objects/' + module.replace('.', '/') + '.olean'
    obj = E / accepted['object_file_in_artifact']
    accepted.update(object_sha256=sha(obj), object_bytes=obj.stat().st_size)
    assert accepted['object_sha256'] == state['object_sha256_after_audit']
    write(accepted['source_file'], (origin / accepted['source_file_in_artifact']).read_bytes())
    p['accepted_research_modules'].append(accepted)
latest['files'] = {}
for label, relative in [('receipt', 'receipt.json'), ('pins', 'pins.json'),
                        ('runner', 'frozen_packet/runner.py'),
                        ('source', 'frozen_packet/sources/P196Research13/BMiddleActual.lean.txt'),
                        ('compile_log', 'logs/02_P196Research13.BMiddleActual_compile.log')]:
    data = (E / relative).read_bytes()
    rel = 'latest_failure/' + relative
    write(rel, data)
    latest['files'][label] = {'artifact_path': relative, 'packet_file': rel,
                             'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}
p['latest_failed_gate'] = latest
p['accepted_exactvalue_publication'] = {
    'commit': '8b9c4572cddec5918bc678e24e07cab77714a0e7', 'module': 'P196Research13.BDeltaOneExactValue',
    'source_sha256': '595e95484dc75a82c03041d4ddd1bc776e76c261a14b945092c56fd299d54e14',
    'object_sha256': '6d75a6f3e530b812a4f575b39c90c2d93352dc4b7d859a641fc4efb6a3249dcd',
    'native_stages_repeated': 0, 'not_a_dependency_of_final_wrapper': True}
for path in [ROOT / 'p196_nonfull_b/research/notes/BMiddleActual_record_repair.json',
             ROOT / 'p196_nonfull_b/research/notes/BMiddleActual.record_repair.diff',
             Path('/tmp/p19613-middle-record-root-review.json'),
             Path('/tmp/p19613-value-projection51662260380-root-review.json')]:
    write('source_reviews/' + path.name, path.read_bytes())
write('README.md', '''# Final actual196 middle contract: held one-target continuation

Only P196Research13.BMiddleActual is compiled, replayed, and imported-audited. Its one public endpoint retains the same actual predecessor, zero shell-boundary carries and the complete padded-middle transition. Its sole source change fixes record layout; all eleven fields, proof terms, theorem statement, and imports are unchanged.

The accepted FullWord and MiddleProjection source/object pairs are restored from the genuine original artifacts, with all original passed-stage evidence retained and no repeated native gates. ExactValue is already accepted and published at8b9c4572; it is not imported by this final wrapper. The original failed aggregate from51662260380 remains FAILED. Both accepted and failed subresults stay separately attributed. The78 accepted P196 imports and official runtime pins are unchanged. No whole-project or P196-resolution claim is made.

Preparation is held. Only source and identity checks are allowed until the parent activates this packet on the existing coordinated ref.
''')
write('source_reviews/controller_history_specialization.diff', ''.join(difflib.unified_diff(
    base.splitlines(True), s.splitlines(True), fromfile='accepted_history_controller_c5ff6a95.py', tofile='final_middle_controller_v6.py')))
write('source_reviews/accepted_research_count_only.diff', ''.join(difflib.unified_diff(
    (BASE / 'accepted_research.py').read_text().splitlines(True), helper.splitlines(True),
    fromfile='accepted_research_44.py', tofile='accepted_research_2.py')))

def nodes(text):
    tree = ast.parse(text)
    return {n.name: n for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}
b, n = nodes(base), nodes(s)
same = ['run_native', 'parse_axioms', 'artifact_path', 'main', 'source_file']
for name in same:
    assert ast.dump(b[name], include_attributes=False) == ast.dump(n[name], include_attributes=False), name
save('source_reviews/native_core_identity.json', {
    'base_runner_sha256': sha(BASE / 'runner.py'), 'new_runner_sha256': sha(G / 'runner.py'),
    'ast_identical_functions': same, 'proof_native_processes_started': 0,
    'original_middle_v5_runtime_and_78_dependencies_unchanged': p['runtime'] == old['runtime'] and p['dependencies'] == old['dependencies']})
p['prepared_files'] = {q.relative_to(G).as_posix(): sha(q) for q in sorted(G.rglob('*'))
                       if q.is_file() and q.name not in ['pins.json', 'MANIFEST.json'] and '__pycache__' not in q.parts}
save('pins.json', p)
print(json.dumps({'gate': str(G), 'runner_sha256': sha(G / 'runner.py'), 'pins_sha256': sha(G / 'pins.json'),
                  'accepted_research_sha256': sha(G / 'accepted_research.py'), 'new_modules': 1,
                  'new_audits': 1, 'accepted_research': 2, 'accepted_P196': 78, 'native_processes_started': 0}))
