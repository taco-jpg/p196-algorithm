from pathlib import Path
import ast, copy, difflib, hashlib, json, shutil

R = Path('/workspace/scratch/4b38b451f007')
BASE = R / 'nonfull_b_fourteenth_following_provenance_v2'
GATE, CI = BASE / 'gate', BASE / 'ci'
OLD = R / 'nonfull_b_fourteenth_following_release_v1/gate'
FAILED = R / 'nonfull_b_fourteenth_following_run51690293759'
sha = lambda raw: hashlib.sha256(raw).hexdigest()

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

def install(name, raw):
    destination = GATE / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)

assert not GATE.exists(), 'preserve any prior repair attempt'
shutil.copytree(OLD, GATE, ignore=shutil.ignore_patterns('__pycache__'))
CI.mkdir()
old = json.loads((OLD / 'pins.json').read_text())
p = copy.deepcopy(old)
original_report = json.loads((FAILED / 'evidence/receipt.json').read_text())
assert original_report['native_processes_started'] == 0 and original_report['modules'] == original_report['steps'] == []
assert original_report['status'] == 'FAILED' and original_report['phase'] == 'accepted_dependency_identity'
assert json.loads((FAILED / 'evidence/pins.json').read_text()) == old
p.update(schema='p196-r13-fourteenth-following-provenance-v2', preparation_hold=True,
    workflow_file='serotine13-fourteenth-following-provenance.yml',
    prior_source_checkpoint='17b64a05c3a2d250153b6f24fc81e63efb9c99b3')
prior = dict(run_id=51690293759, run_attempt=1,
    source_commit='16c3ddecb825b3534a20c0d815f51cbe5ee95480', artifact_id=17810309575,
    zip_sha256='b9d2dba5c882e5a320687b5bfa15c0460380f7a6df37e0eaf61299b530229a94',
    aggregate_status='FAILED', phase='accepted_dependency_identity',
    error='ValueError: only the two observed unused original-job provenance records',
    new_native_processes=0, accepted_new_modules=[], files={})
for name, path in [
    ('receipt.json', FAILED / 'evidence/receipt.json'),
    ('pins.json', FAILED / 'evidence/pins.json'),
    ('runner.py', FAILED / 'evidence/frozen_packet/runner.py'),
    ('accepted_objects.py', FAILED / 'evidence/frozen_packet/accepted_objects.py'),
    ('workflow_job.log', FAILED / 'workflow_job.log')
]:
    raw = path.read_bytes()
    local = 'prior_restoration_failure/' + name
    install(local, raw)
    prior['files'][name] = dict(path=local, bytes=len(raw), sha256=sha(raw))
p['prior_restoration_failure'] = prior
original93_path = R / 'nonfull_b_twelfth_final_run51678333356/evidence/pins.json'
original93_raw = original93_path.read_bytes()
assert sha(original93_raw) == 'a1365cd38568b152b702b79d8b1a4a3280837c0c006d04e1e1cedca3e6fd6f59'
assert json.loads(original93_raw)['dependencies'] == old['dependencies']
install('provenance/required_original93_pins.json', original93_raw)
helper = (OLD / 'accepted_objects.py').read_text()
before = '''            require([pin['module'] for pin in provenance] == [
                'P196.Direct196Overflow.ZeroGapBValue', 'P196.Foundations.IncomingCarry'],
                'only the two observed unused original-job provenance records')
'''
after = '''            if provenance:
                require([pin['module'] for pin in provenance] == [
                    'P196.Direct196Overflow.ZeroGapBValue', 'P196.Foundations.IncomingCarry'],
                    'only the two observed unused original-job provenance records')
            else:
                # Original successful run51678333356 supplies this exact93-row closure.
                relative = 'provenance/required_original93_pins.json'
                identity = 'a1365cd38568b152b702b79d8b1a4a3280837c0c006d04e1e1cedca3e6fd6f59'
                original_raw = self.source_file(relative).read_bytes()
                carrier = self.p['accepted_research_artifacts']['accepted_twelfth_control']
                require(digest(original_raw) == identity == self.p['prepared_files'].get(relative) and
                        carrier['pins_sha256'] == identity and carrier['artifact_id'] == 17806057316 and
                        carrier['run_id'] == 51678333356,
                        'exact originally accepted93-input carrier, with current frozen original pins')
                original93 = json.loads(original_raw)['dependencies']
                current93 = self.p['dependencies']
                names93 = {pin['module'] for pin in current93}
                require(current93 == original93 and len(current93) == len(names93) == 93 and
                        self.p['dependency_count'] == 93 and
                        {'P196.Direct196Overflow.ZeroGapBValue', 'P196.Foundations.IncomingCarry'} <= names93 and
                        self.p['original_job_provenance_compatibility'] == {},
                        'empty provenance only for the exact required original93 complete accepted tuples')
                self.report['required_original93_pins_sha256'] = identity
                self.report['required_original93_closure_bound'] = True
'''
assert helper.count(before) == 1
helper = helper.replace(before, after, 1)
ast.parse(helper)
install('accepted_objects.py', helper.encode())
p['object_helper_repair'] = dict(status='OBSERVED_RESTORATION_ERROR_NARROW_COMPATIBILITY_REPAIR',
    original_helper_sha256=sha((OLD / 'accepted_objects.py').read_bytes()),
    repaired_helper_sha256=sha(helper.encode()), before=before, after=after,
    required_original93_pins_sha256=sha(original93_raw),
    original93_acceptance_pin=copy.deepcopy(p['accepted_research_artifacts']['accepted_twelfth_control']))
runner = (OLD / 'runner.py').read_text()
for before_text, after_text in [(old['schema'], p['schema']), (old['workflow_file'], p['workflow_file'])]:
    assert before_text in runner
    runner = runner.replace(before_text, after_text)
marker = "        require(self.p['original_job_provenance_only_dependencies'] == [] and\n"
assert runner.count(marker) == 1
runner = runner.replace(marker, '        self.check_prior_restoration_failure()\n' + marker, 1)
method = '''    def check_prior_restoration_failure(self):
        pin = self.p['prior_restoration_failure']
        raw = {}
        for name, identity in pin['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original zero-native following-gate evidence')
            raw[name] = data
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                pin['run_id'] == 51690293759 and pin['artifact_id'] == 17810309575,
                'genuine original following-gate run/source/attempt')
        require(report['status'] == pin['aggregate_status'] == 'FAILED' and
                report['phase'] == pin['phase'] == 'accepted_dependency_identity' and
                report['error'] == pin['error'] ==
                    'ValueError: only the two observed unused original-job provenance records',
                'retain the actual pre-native compatibility failure')
        require(report['pins_sha256'] == digest(raw['pins.json']) and
                report['runner_sha256'] == digest(raw['runner.py']) and
                report['native_processes_started'] == pin['new_native_processes'] == 0 and
                report['modules'] == report['steps'] == pin['accepted_new_modules'] == [] and
                all(report[k] == 0 for k in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']),
                'original source/controller identity and zero attempted native stages')
        require(pin['error'].encode() in raw['workflow_job.log'], 'original actual job diagnostic')
        for key in ['modules', 'module_count', 'dependencies', 'dependency_count',
                    'accepted_research_modules', 'accepted_research_artifacts',
                    'accepted_phase_modules', 'accepted_phase_artifact', 'accepted_phase_temporal_carrier',
                    'accepted_sharp_guard_module', 'accepted_sharp_guard_artifact',
                    'accepted_A6', 'accepted_Gate12', 'accepted_Gate5',
                    'runtime', 'toolchain', 'resource_limits', 'allowed_axioms', 'scope', 'claims',
                    'original_job_provenance_only_dependencies', 'original_job_provenance_compatibility']:
            require(self.p[key] == original[key], 'unchanged mathematical/native input: ' + key)
        for name, identity in original['prepared_files'].items():
            if name not in ['runner.py', 'accepted_objects.py']:
                require(self.p['prepared_files'].get(name) == identity,
                        'unchanged original frozen mathematical and helper input: ' + name)
        fix = self.p['object_helper_repair']
        current = self.source_file('accepted_objects.py').read_bytes()
        require(digest(raw['accepted_objects.py']) == fix['original_helper_sha256'] ==
                    original['prepared_files']['accepted_objects.py'] and
                digest(current) == fix['repaired_helper_sha256'] and
                raw['accepted_objects.py'].decode().count(fix['before']) == 1 and
                raw['accepted_objects.py'].decode().replace(fix['before'], fix['after'], 1).encode() == current,
                'only the exact reviewed empty-provenance helper branch changes')
        require(fix['original93_acceptance_pin'] ==
                    self.p['accepted_research_artifacts']['accepted_twelfth_control'] and
                fix['required_original93_pins_sha256'] ==
                    self.p['prepared_files']['provenance/required_original93_pins.json'],
                'exact genuinely accepted original93-input provenance')
        self.report['prior_restoration_failure'] = pin
        self.report['prior_restoration_failure_preserved'] = True
        self.save()

'''
marker = '    def restore_accepted_phase(self):\n'
assert runner.count(marker) == 1
runner = runner.replace(marker, method + marker, 1)
ast.parse(runner)
install('runner.py', runner.encode())
for name in ['runner.py', 'accepted_objects.py']:
    delta = ''.join(difflib.unified_diff((OLD / name).read_text().splitlines(True),
        (GATE / name).read_text().splitlines(True), fromfile='actual_failed/' + name,
        tofile='narrow_original93_repair/' + name))
    (CI / (name + '.diff')).write_text(delta)
def functions(text):
    return {n.name: ast.dump(n, include_attributes=False) for n in ast.walk(ast.parse(text)) if isinstance(n, ast.FunctionDef)}
old_functions, new_functions = functions((OLD / 'runner.py').read_text()), functions(runner)
unchanged = ['run_native', 'parse_axioms', 'parse_axioms_text', 'artifact_path', 'dedup',
    'main', 'utc_now', 'source_file', 'imports', 'verify_candidates', 'check_closure', 'restore_accepted_phase']
assert all(old_functions[name] == new_functions[name] for name in unchanged)
for name in ['runtime_reuse.py', 'accepted_research.py', 'accepted_phase.py']:
    assert (GATE / name).read_bytes() == (OLD / name).read_bytes()
p['prepared_files'] = {f.relative_to(GATE).as_posix(): sha(f.read_bytes()) for f in sorted(GATE.rglob('*'))
    if f.is_file() and f.relative_to(GATE).as_posix() != 'pins.json' and '__pycache__' not in f.parts}
save(GATE / 'pins.json', p)
save(CI / 'controller_delta.json', dict(status='SOURCE_ONLY_NARROW_REPAIR_NATIVE_PENDING',
    original_run_id=51690293759, original_phase='accepted_dependency_identity', original_new_native_processes=0,
    original_mathematical_targets_unchanged=True, scope=[21, 43], accepted_closure=[93, 68, 7, 1],
    unchanged_runner_function_asts=unchanged, untouched_identity_helpers=['accepted_research.py', 'accepted_phase.py', 'runtime_reuse.py'],
    original_two_record_provenance_case_retained=True, empty_case_requires_exact_original93_complete_tuples=True,
    original93_pins_sha256=sha(original93_raw), current_native_processes=0, ref_mutations=0))
for name in ['evidence_review.json', 'audit_original_failure.py', 'publication_readback.json']:
    shutil.copyfile(FAILED / name, CI / ('original_failure_' + name))
for path in sorted(FAILED.glob('root*review*')):
    if path.is_file():
        shutil.copyfile(path, CI / path.name)
print(json.dumps(dict(prepared_files=len(p['prepared_files']), pins_sha256=sha((GATE / 'pins.json').read_bytes()),
    runner_sha256=sha(runner.encode()), helper_sha256=sha(helper.encode()),
    scope=[21, 43], accepted_closure=[93, 68, 7, 1], native_processes=0)))
