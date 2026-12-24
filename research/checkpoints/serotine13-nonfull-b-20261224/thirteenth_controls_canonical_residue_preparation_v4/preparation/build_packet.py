from pathlib import Path
import ast
import copy
import difflib
import hashlib
import json
import re
import shutil

R = Path('/workspace/scratch/4b38b451f007')
OLD = R / 'nonfull_b_thirteenth_controls_bool_api_release_v3/gate'
BASE = R / 'nonfull_b_thirteenth_controls_canonical_residue_v4'
GATE, CI = BASE / 'gate', BASE / 'ci'
EVIDENCE = R / 'nonfull_b_thirteenth_bool_api_run51684967296'
REPAIR = R / 'p196_twelfth_canonical_residue_arithmetic_repair'
HELPER = R / 'p196_following_full_type_audit_helper'
SIGNATURE = 'P196Research13.BTwelfthResidueSignature'
CANONICAL = 'P196Research13.BTwelfthCanonicalResidue'
LABEL = 'accepted_twelfth_residue_signature'
sha = lambda b: hashlib.sha256(b).hexdigest()
save = lambda p, v: p.write_text(json.dumps(v, indent=2, sort_keys=True) + '\n')
assert not GATE.exists(), 'never overwrite a previously frozen packet'
GATE.mkdir(parents=True)
CI.mkdir()
prior = json.loads((OLD / 'pins.json').read_text())
assert prior['preparation_hold'] is False and prior['module_count'] == 13
p = copy.deepcopy(prior)
for name, identity in prior['prepared_files'].items():
    raw = (OLD / name).read_bytes()
    assert sha(raw) == identity
    dest = GATE / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(raw)

accepted = json.loads((EVIDENCE / 'accepted_tuples.json').read_text())
assert len(accepted['modules']) == 1
accepted_row = accepted['modules'][0]
assert accepted_row['module'] == SIGNATURE
original = json.loads((EVIDENCE / 'evidence/pins.json').read_text())
report = json.loads((EVIDENCE / 'evidence/receipt.json').read_text())
assert original == prior
assert report['status'] == 'FAILED' and report['native_processes_started'] == 4
assert report['modules'][0]['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
assert report['modules'][1]['module'] == CANONICAL
assert report['modules'][1]['status'] == 'STARTING'

p['schema'] = 'p196-r13-thirteenth-controls-canonical-residue-v4'
p['workflow_file'] = 'serotine13-thirteenth-controls-canonical-residue.yml'
p['preparation_hold'] = True
p['prior_source_checkpoint'] = '2f727a5340ef0eb2049d8516d2f43dc1405e0fdf'
p['module_count'] = 12
p['modules'] = copy.deepcopy(prior['modules'][1:])
p['scope'].update(new_modules=12, new_public_endpoints=50,
                  full_type_imported_examples=50, accepted_research_modules=62)
p['source_checkpoints']['twelfth_residue_signature_acceptance'] = p['prior_source_checkpoint']

signature_target = prior['modules'][0]
binding = json.loads((HELPER / 'genuine_signature_full_type_audit_binding.json').read_text())
new_accepted = {key: accepted_row[key] for key in [
    'module', 'module_status', 'source_bytes', 'source_sha256',
    'source_file_in_artifact', 'object_bytes', 'object_sha256',
    'object_file_in_artifact', 'audited_endpoints']}
new_accepted.update(artifact_label=LABEL, imports=signature_target['imports'],
    source_file='accepted_research_sources/P196Research13/BTwelfthResidueSignature.lean.txt',
    full_type_audit=binding)
source = (EVIDENCE / 'evidence' / accepted_row['source_file_in_artifact']).read_bytes()
audit = (EVIDENCE / 'evidence' / accepted_row['audit_file_in_artifact']).read_bytes()
assert sha(source) == new_accepted['source_sha256']
assert sha(audit) == binding['sha256']
for name, raw in [(new_accepted['source_file'], source), (binding['file'], audit)]:
    dest = GATE / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(raw)
(GATE / signature_target['source_file']).unlink()
(GATE / signature_target['audit_file']).unlink()
p['accepted_research_modules'].append(new_accepted)
p['accepted_research_artifacts'][LABEL] = accepted['artifact_pin']

p['prior_failed_native_execution'] = p.pop('latest_failed_native_execution')
latest_files = {}
sources = {
    'receipt.json': EVIDENCE / 'evidence/receipt.json',
    'pins.json': EVIDENCE / 'evidence/pins.json',
    'runner.py': EVIDENCE / 'evidence/frozen_packet/runner.py',
    'BTwelfthResidueSignature.lean.txt': EVIDENCE / 'evidence' / accepted_row['source_file_in_artifact'],
    'BTwelfthResidueSignature.ImportedAudit.lean.txt': EVIDENCE / 'evidence' / accepted_row['audit_file_in_artifact'],
    'BTwelfthCanonicalResidue.lean.txt': EVIDENCE / 'evidence/frozen_packet' / prior['modules'][1]['source_file'],
    'failed_compile.log': EVIDENCE / 'evidence/logs/01_P196Research13.BTwelfthCanonicalResidue_compile.log',
}
for phase in ['compile', 'replay', 'imported_audit']:
    sources['signature_' + phase + '.log'] = EVIDENCE / ('evidence/logs/00_' + SIGNATURE + '_' + phase + '.log')
for name, file in sources.items():
    raw = file.read_bytes()
    target = GATE / 'latest_partial_failure' / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    latest_files[name] = dict(path=target.relative_to(GATE).as_posix(), bytes=len(raw), sha256=sha(raw))
p['latest_failed_native_execution'] = dict(
    artifact_pin=accepted['artifact_pin'], permanent_carrier=p['prior_source_checkpoint'],
    original_native_processes=4, accepted_modules=[SIGNATURE],
    failed_module=CANONICAL, failed_phase=report['phase'], error=report['error'],
    files=latest_files)

repair_raw = (REPAIR / 'candidate/BTwelfthCanonicalResidue.lean.txt').read_bytes()
assert sha(repair_raw) == '35e84af11a29a781463765549794d6ec1e54c6575c1403cdb2bd3e42faf9bbde'
canonical = p['modules'][0]
assert canonical['module'] == CANONICAL
assert (REPAIR / 'candidate/BTwelfthCanonicalResidue.ImportedAudit.lean.txt').read_bytes() == (GATE / canonical['audit_file']).read_bytes()
(GATE / canonical['source_file']).write_bytes(repair_raw)
canonical.update(source_sha256=sha(repair_raw), source_bytes=len(repair_raw))
p['canonical_residue_repair'] = dict(
    module=CANONICAL, status='OBSERVED_COMPILER_ERROR_REPAIR_NATIVE_PENDING',
    original_source_file=latest_files['BTwelfthCanonicalResidue.lean.txt']['path'],
    original_source_sha256=prior['modules'][1]['source_sha256'],
    original_source_bytes=prior['modules'][1]['source_bytes'],
    repaired_source_sha256=canonical['source_sha256'], repaired_source_bytes=canonical['source_bytes'],
    unchanged_audit_sha256=canonical['audit_sha256'], unchanged_public_types=5,
    last_three_public_proof_bodies_unchanged=True)

helper = (HELPER / 'accepted_research.py').read_text()
assert sha(helper.encode()) == '55f172e324b87731dab239d295b0cb43db777ffd4941b0bd2460d3868a9cf475'
assert helper.count("== 61, 'exact61 accepted research objects'") == 1
assert helper.count("self.report['prior_compilations_reused'] = 61") == 1
helper = helper.replace("== 61, 'exact61 accepted research objects'", "== 62, 'exact62 accepted research objects'")
helper = helper.replace("self.report['prior_compilations_reused'] = 61", "self.report['prior_compilations_reused'] = 62")
(GATE / 'accepted_research.py').write_text(helper)

runner = (OLD / 'runner.py').read_text()
runner = runner.replace('Verify only the thirteen new original', 'Verify only the twelve remaining original')
runner = runner.replace("MODULES = ['P196Research13.BTwelfthResidueSignature', ", 'MODULES = [')
runner = runner.replace("NAMESPACES = {'P196Research13.BTwelfthResidueSignature': 'P196Research13.BTwelfthResidueSignature', ", 'NAMESPACES = {')
for before, after in [
    ('p196-r13-thirteenth-controls-bool-api-v3', p['schema']),
    ('serotine13-thirteenth-controls-bool-api.yml', p['workflow_file']),
    ('fixed thirteen-module source-reviewed schema', 'fixed selective twelve-module source-reviewed schema'),
    ("self.p['module_count'] == 13", "self.p['module_count'] == 12"),
    ('exact thirteen new modules in dependency order', 'exact twelve remaining modules in dependency order'),
    ('only thirteen new mathematical targets', 'only twelve remaining mathematical targets'),
    ("len(audited) == 54, 'exact54 public endpoints across thirteen new modules'", "len(audited) == 50, 'exact50 public endpoints across twelve remaining modules'"),
    ("== 61,\n                'exact61 accepted research dependencies'", "== 62,\n                'exact62 accepted research dependencies'"),
    ("'accepted_twelfth_control': 1},", "'accepted_twelfth_control': 1, 'accepted_twelfth_residue_signature': 1},"),
    ('candidate_module_count=13, audited_declaration_count=54', 'candidate_module_count=12, audited_declaration_count=50'),
    ('accepted_research_dependency_count=61', 'accepted_research_dependency_count=62'),
    ('exact complete closure: thirteen new,91 accepted P196,61 research,zero phase imports', 'exact complete closure: twelve remaining,91 accepted P196,62 research,zero phase imports'),
    ("self.report['proof_module_compilations'] == 13", "self.report['proof_module_compilations'] == 12"),
    ("self.report['mathematical_module_replays'] == 13", "self.report['mathematical_module_replays'] == 12"),
    ("self.report['imported_audit_compilations'] == 13", "self.report['imported_audit_compilations'] == 12"),
    ("self.report['native_processes_started'] == 39, 'all39 new native stages completed'", "self.report['native_processes_started'] == 36, 'all36 remaining native stages completed'"),
    ('all61 accepted research objects unchanged', 'all62 accepted research objects unchanged'),
]:
    assert before in runner, before
    runner = runner.replace(before, after)
runner = runner.replace('        self.check_prior_restoration_failure()\n',
                        '        self.check_latest_partial_failure()\n        self.check_prior_restoration_failure()\n', 1)

start = runner.index('    def check_prior_restoration_failure(self):')
end = runner.index('    def restore_accepted_phase(self):', start)
historical = runner[start:end]
historical = historical.replace('require(self.p[key] == original[key],',
                                'require(self.original_full_scope_pins[key] == original[key],')
historical = historical.replace("len(original['modules']) == len(self.p['modules']) == 13",
                                "len(original['modules']) == len(self.original_full_scope_pins['modules']) == 13")
historical = historical.replace("zip(self.p['modules'], original['modules'])",
                                "zip(self.original_full_scope_pins['modules'], original['modules'])")
historical = historical.replace("new_source = self.source_file(current['source_file']).read_bytes()",
    "new_path = (self.p['latest_failed_native_execution']['files']['BTwelfthResidueSignature.lean.txt']['path']\n"
    "                        if module == 'P196Research13.BTwelfthResidueSignature' else current['source_file'])\n"
    "            new_source = self.source_file(new_path).read_bytes()")
historical = historical.replace("pin = self.p['latest_failed_native_execution']", "pin = self.p['prior_failed_native_execution']")
historical = historical.replace("self.report['latest_failed_native_execution'] = pin", "self.report['prior_failed_native_execution'] = pin")
historical = historical.replace("self.report['latest_failed_native_execution_preserved'] = True", "self.report['prior_failed_native_execution_preserved'] = True")
runner = runner[:start] + historical + runner[end:]

latest_method = '''    def check_latest_partial_failure(self):
        pin = self.p['latest_failed_native_execution']
        artifact = pin['artifact_pin']
        raw = {}
        for name, identity in pin['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact latest partial-success and failed-continuation evidence')
            raw[name] = data
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        self.original_full_scope_pins = original
        require(report['workflow_commit'] == artifact['source_commit'] and
                str(report['workflow_run']) == str(artifact['run_id']) and
                str(report['workflow_attempt']) == str(artifact['run_attempt']),
                'original partial-success workflow identity')
        require(report['status'] == artifact['aggregate_status'] == 'FAILED' and
                artifact['expected_conclusion'] == 'failure' and
                report['phase'] == pin['failed_phase'] == '01_P196Research13.BTwelfthCanonicalResidue_compile' and
                report['error'] == pin['error'], 'preserve the actual failed aggregate and phase')
        require(report['pins_sha256'] == digest(raw['pins.json']) == artifact['pins_sha256'] and
                report['runner_sha256'] == digest(raw['runner.py']) == artifact['runner_sha256'],
                'exact actually executed parent inputs')
        require(report['native_processes_started'] == pin['original_native_processes'] == 4 and
                len(report['steps']) == 4 and len(report['modules']) == 2 and
                all(report[key] == 1 for key in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']),
                'only three Signature gates passed before the second-target failure')
        signature = 'P196Research13.BTwelfthResidueSignature'
        canonical = 'P196Research13.BTwelfthCanonicalResidue'
        require(pin['accepted_modules'] == [signature] and pin['failed_module'] == canonical and
                report['modules'][0]['module'] == signature and
                report['modules'][0]['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                report['modules'][1]['module'] == canonical and
                report['modules'][1]['status'] == 'STARTING', 'exact accepted and failed module distinction')
        selected = [row for row in self.p['accepted_research_modules'] if row['module'] == signature]
        require(len(selected) == 1 and selected[0]['artifact_label'] == 'accepted_twelfth_residue_signature' and
                self.p['accepted_research_artifacts']['accepted_twelfth_residue_signature'] == artifact,
                'restore Signature from the genuine original carrier only')
        accepted, state = selected[0], report['modules'][0]
        require(state['same_object'] is True and state['source_sha256'] == accepted['source_sha256'] and
                all(state[key] == accepted['object_sha256'] for key in [
                    'object_sha256_before_replay', 'object_sha256_after_replay', 'object_sha256_after_audit']),
                'one original accepted Signature object through its three successful gates')
        require(self.source_file(accepted['source_file']).read_bytes() == raw['BTwelfthResidueSignature.lean.txt'] and
                digest(raw['BTwelfthResidueSignature.lean.txt']) == accepted['source_sha256'],
                'byte-identical accepted Signature source')
        self.check_original_full_type_audit(accepted, original['modules'][0],
                                           raw['BTwelfthResidueSignature.ImportedAudit.lean.txt'])
        for index, phase in enumerate(['compile', 'replay', 'imported_audit']):
            step = report['steps'][index]
            log = raw['signature_' + phase + '.log']
            require(step['label'] == '00_' + signature + '_' + phase and step['exit'] == 0 and
                    step['status'] == 'PASSED' and not step['wall_timeout'] and
                    step['limits'] == self.p['resource_limits'] and digest(log) == step['log_sha256'],
                    'genuine successful Signature stage and exact raw log')
            command = step['command']
            if phase == 'replay':
                require(len(command) == 2 and Path(command[0]).name == 'lean4checker' and
                        command[1] == signature, 'original sole explicit Signature checker target')
            else:
                require(Path(command[0]).name == 'lean' and '-j1' in command and
                        '-DwarningAsError=true' in command, 'original strict Signature Lean command')
                require(('-o' in command) == (phase == 'compile'), 'distinct compile and imported audit stages')
                if phase == 'imported_audit':
                    require(self.parse_axioms_text(log.decode()) == state['axioms'] and
                            set(state['axioms']) == set(accepted['audited_endpoints']) and
                            all(set(xs) <= set(ALLOWED) for xs in state['axioms'].values()),
                            'actual full-type Signature audit with only standard axioms')
        failed = report['steps'][3]
        require(failed['label'] == pin['failed_phase'] and failed['status'] == 'FAILED' and
                failed['exit'] == 1 and not failed['wall_timeout'] and
                failed['limits'] == self.p['resource_limits'] and
                failed['log_sha256'] == digest(raw['failed_compile.log']) and
                'no goals to be solved' in raw['failed_compile.log'].decode() and
                'omega could not prove the goal' in raw['failed_compile.log'].decode(),
                'actual redundant-tactic and arithmetic failures remain failure evidence')
        require([r['module'] for r in original['modules']] == [signature] + MODULES and
                [r['module'] for r in self.p['modules']] == MODULES,
                'remove only the accepted first module from the fresh stage list')
        for key in ['dependencies', 'accepted_phase_modules', 'runtime', 'toolchain',
                    'resource_limits', 'allowed_axioms', 'original_job_provenance_only_dependencies',
                    'original_job_provenance_compatibility', 'prior_restoration_failure', 'proof_body_repairs']:
            require(self.p[key] == original[key], 'unchanged accepted/native historical binding: ' + key)
        require(self.p['prior_failed_native_execution'] == original['latest_failed_native_execution'],
                'earlier Bool API failure retained exactly')
        require(self.p['accepted_research_modules'][:-1] == original['accepted_research_modules'] and
                self.p['accepted_research_modules'][-1] == accepted and
                {k: v for k, v in self.p['accepted_research_artifacts'].items()
                 if k != 'accepted_twelfth_residue_signature'} == original['accepted_research_artifacts'],
                'all old accepted research tuples unchanged; only genuine Signature added')
        require([r['module'] for r in self.p['accepted_research_modules'] if 'full_type_audit' in r] == [signature],
                'strict opt-in full-type restoration only for this accepted Signature')
        fix = self.p['canonical_residue_repair']
        require(fix['module'] == canonical and fix['status'] == 'OBSERVED_COMPILER_ERROR_REPAIR_NATIVE_PENDING',
                'only the reviewed CanonicalResidue proof repair')
        for current, old in zip(self.p['modules'], original['modules'][1:]):
            if current['module'] != canonical:
                require(current == old, 'unchanged pending source and full audit: ' + current['module'])
                continue
            old_source = raw['BTwelfthCanonicalResidue.lean.txt']
            new_source = self.source_file(current['source_file']).read_bytes()
            require(len(old_source) == fix['original_source_bytes'] == old['source_bytes'] and
                    digest(old_source) == fix['original_source_sha256'] == old['source_sha256'] and
                    len(new_source) == fix['repaired_source_bytes'] == current['source_bytes'] and
                    digest(new_source) == fix['repaired_source_sha256'] == current['source_sha256'],
                    'exact observed original and reviewed arithmetic repair')
            restored = dict(current)
            restored.update(source_sha256=old['source_sha256'], source_bytes=old['source_bytes'])
            require(restored == old and current['audit_sha256'] == fix['unchanged_audit_sha256'],
                    'all imports, endpoints and complete typed audit unchanged')
            def headers(data):
                text = data.decode()
                return [text[m.start():text.index(':= by', m.start())]
                        for m in re.finditer(r'^theorem\\s+', text, re.M)]
            require(headers(old_source) == headers(new_source) and len(headers(new_source)) == 5,
                    'all five complete public theorem statements unchanged')
            marker = b'theorem canonical_odd_zero_iff'
            require(old_source[old_source.index(marker):] == new_source[new_source.index(marker):],
                    'last three public proofs unchanged')
        self.report['latest_failed_native_execution'] = pin
        self.report['latest_failed_native_execution_preserved'] = True
        self.report['accepted_signature_native_stages_repeated'] = 0
        self.save()

'''
runner = runner.replace('    def check_prior_restoration_failure(self):', latest_method + '    def check_prior_restoration_failure(self):', 1)
ast.parse(runner)
(GATE / 'runner.py').write_text(runner)

all_sources = {}
for row in p['modules'] + p['accepted_research_modules']:
    raw = (GATE / row['source_file']).read_bytes()
    assert len(raw) == row['source_bytes'] and sha(raw) == row['source_sha256']
    imps = re.findall(r'^import\s+([^\s]+)', raw.decode(), re.M)
    if 'imports' in row:
        assert imps == row['imports']
    all_sources[row['module']] = imps
old_deps = {row['module']: row for row in p['dependencies']}
needed, pending = set(), [row['module'] for row in p['modules']]
while pending:
    m = pending.pop()
    if m in needed:
        continue
    needed.add(m)
    if m in all_sources:
        pending.extend(all_sources[m])
    elif m in old_deps:
        pending.extend(old_deps[m]['imports'])
    else:
        assert m in ['Std', 'Lean', 'Init'] or m.startswith(('Std.', 'Lean.', 'Init.')), m
expected = set(all_sources) | set(old_deps)
assert {m for m in needed if not (m in ['Std','Lean','Init'] or m.startswith(('Std.','Lean.','Init.')))} == expected
assert len(old_deps) == 91 and len(p['accepted_research_modules']) == 62
save(GATE / 'source_closure.json', dict(new_targets=12, accepted_dependencies=153,
    accepted_p196=91, accepted_research=62, accepted_phase=0, source_imports=all_sources,
    exact_required_p196=sorted(old_deps), new_native_processes=0))
(GATE / 'README.md').write_text('''# Selective remaining twelve-module gate

The original run51684967296 genuinely accepted BTwelfthResidueSignature through compilation, same-object official replay, and its four complete-type imported audits. The aggregate failed in BTwelfthCanonicalResidue. This continuation restores that accepted object from its exact original failed artifact and never repeats its successful native stages.

Fresh scope: twelve remaining modules, fifty complete-type public endpoint audits, and thirty-six native stages. Only the observed CanonicalResidue proof arithmetic changes; all five public statements and its full audit remain unchanged. The other eleven sources and audits match the actually executed parent packet. Earlier zero-native restoration and one-failed-compile evidence remain preserved. The mathematical import closure is exactly91 accepted P196 modules and62 accepted research modules; the same two unused original-job provenance records remain strictly identity-validated without entering the object root.

The controller uses the reviewed strict opt-in original-full-type audit branch only for Signature. All existing legacy audit restoration remains unchanged. Runtime, official checker, resource limits, exact-object checks, axiom parser, native-stage execution, and stop-on-failure behavior remain unchanged. This held packet starts no native process until root review and coordinated release. No general branch exclusion or P196 resolution is claimed.
''')

review_dest = CI / 'source_reviews'
review_dest.mkdir()
for folder, prefix in [(REPAIR, 'canonical_repair'), (HELPER, 'full_type_helper')]:
    for file in sorted(folder.rglob('*')):
        if file.is_file() and '__pycache__' not in file.parts:
            target = review_dest / prefix / file.relative_to(folder)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(file.read_bytes())
for file in ['root_original_evidence_review.json', 'evidence_review.json', 'accepted_tuples.json', 'publication_readback.json']:
    shutil.copyfile(EVIDENCE / file, review_dest / file)
for name in ['runner.py', 'accepted_research.py']:
    diff = ''.join(difflib.unified_diff((OLD/name).read_text().splitlines(True),
        (GATE/name).read_text().splitlines(True), fromfile='executed_v3/'+name, tofile='held_v4/'+name))
    (CI / (name + '.diff')).write_text(diff)
old_ast, new_ast = ast.parse((OLD/'runner.py').read_text()), ast.parse(runner)
old_functions = {n.name: ast.dump(n, include_attributes=False) for n in ast.walk(old_ast) if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
new_functions = {n.name: ast.dump(n, include_attributes=False) for n in ast.walk(new_ast) if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
unchanged = ['run_native','parse_axioms','parse_axioms_text','artifact_path','dedup','main','utc_now','source_file','restore_accepted_phase']
assert all(old_functions[n] == new_functions[n] for n in unchanged)
save(CI/'controller_delta.json',dict(status='SOURCE_ONLY_SELECTIVE_CONTINUATION_NATIVE_PENDING',
    fixed_scope=[12,50], original_run=51684967296, accepted_original_scope=[1,4],
    accepted_closure=[91,62,0], unchanged_critical_function_asts=unchanged,
    native_stage_body_change='Only final stage totals13->12 and39->36, accepted-object count description61->62.',
    unchanged_other_sources_and_full_audits=11, accepted_signature_stages_repeated=0,
    original_aggregate_preserved='FAILED', native_processes=0))
p['prepared_files'] = {f.relative_to(GATE).as_posix(): sha(f.read_bytes())
    for f in sorted(GATE.rglob('*')) if f.is_file() and f.name != 'pins.json'}
save(GATE/'pins.json',p)
print(json.dumps(dict(scope=[12,50],closure=[91,62,0],prepared_files=len(p['prepared_files']),
    runner_sha256=sha((GATE/'runner.py').read_bytes()), pins_sha256=sha((GATE/'pins.json').read_bytes()),
    helper_sha256=sha((GATE/'accepted_research.py').read_bytes()), native_processes=0)))
