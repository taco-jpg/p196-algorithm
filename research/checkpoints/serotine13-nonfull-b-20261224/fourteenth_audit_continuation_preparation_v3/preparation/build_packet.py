from pathlib import Path
import ast, difflib, hashlib, json, shutil

ROOT = Path('/workspace/scratch/4b38b451f007')
BASE = ROOT / 'nonfull_b_fourteenth_audit_continuation_v3'
GATE, CI = BASE / 'gate', BASE / 'ci'
ACTUAL = ROOT / 'nonfull_b_fourteenth_provenance_run51691883935'
FROZEN = ACTUAL / 'evidence/frozen_packet'
REPAIR = ROOT / 'p196_fourteenth_audit_alpha_repair'
sha = lambda data: hashlib.sha256(data).hexdigest()

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

CI.mkdir(parents=True, exist_ok=True)
assert not (GATE / 'pins.json').exists(), 'preserve any previous prepared packet'
original = json.loads((ACTUAL / 'evidence/pins.json').read_text())
p = json.loads(json.dumps(original))
for name, identity in original['prepared_files'].items():
    raw = (FROZEN / name).read_bytes()
    assert sha(raw) == identity
    target = GATE / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)

partial = json.loads((ACTUAL / 'partial_compile_replay.json').read_text())
reuse = {key: partial[key] for key in ['artifact_pin', 'source_sha256', 'source_bytes',
    'object_sha256', 'object_bytes', 'object_file_in_artifact',
    'original_post_failed_audit_hash_recorded', 'fully_accepted_module',
    'original_successful_native_steps']}
artifact_names = ['receipt.json', 'pins.json', 'frozen_packet/runner.py',
    partial['source_file_in_artifact'], partial['original_audit_file_in_artifact'],
    'frozen_packet/' + p['modules'][1]['audit_file']]
artifact_names += ['logs/' + step['label'] + '.log' for step in
    partial['original_successful_native_steps'] + [partial['original_failed_imported_audit_step']]]
reuse['files'] = {}
for name in artifact_names:
    raw = (ACTUAL / 'evidence' / name).read_bytes()
    relative = 'prior_compile_replay/' + name
    target = GATE / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    reuse['files'][name] = dict(path=relative, bytes=len(raw), sha256=sha(raw))
reuse['audit_repairs'] = {}
for index, names, classification in [(0, ['ha', 'hL', 'hp'], 'observed_unused_binder_error'),
                                     (1, ['ht', 'hcan', 'hp'], 'preventive_same_pattern_unrun')]:
    row = p['modules'][index]
    path = row['audit_file']
    before = (GATE / path).read_bytes()
    after = (REPAIR / 'repaired' / Path(path).name).read_bytes()
    expected = before.decode()
    for name in names:
        token = '(' + name + ' :'
        assert expected.count(token) == 1
        expected = expected.replace(token, '(_' + name + ' :', 1)
    assert after == expected.encode()
    (GATE / path).write_bytes(after)
    row.update(audit_bytes=len(after), audit_sha256=sha(after))
    reuse['audit_repairs'][path] = dict(classification=classification,
        original_sha256=sha(before), repaired_sha256=sha(after), binder_names=names)
p['modules'][0]['compile_mode'] = 'reuse_prior_compile_replay'
p['prior_compile_replay'] = reuse
p['schema'] = 'p196-r13-fourteenth-audit-continuation-v3'
p['workflow_file'] = 'serotine13-fourteenth-audit-continuation.yml'
p['preparation_hold'] = True
p['prior_source_checkpoint'] = '1b8aa5330a1ba0b329b0334bf6ab7367d61a6b3b'
p['scope'] = dict(original['scope'], fresh_mathematical_compilations=20,
    fresh_official_replays=20, fresh_imported_audits=21, fresh_native_processes=61,
    prior_compilations_reused=1, prior_replays_reused=1)
p['audit_only_repair_checkpoint'] = '9970e5ce4cee00a28454362b74408379ed610031'

s = (FROZEN / 'runner.py').read_text()
def replace(before, after):
    global s
    assert s.count(before) == 1, before
    s = s.replace(before, after, 1)

replace('module subresults are reused. Each new target receives\nstrict compilation, same-object official replay, and a separate imported audit.',
        'module subresults are reused. The first target reuses its passed compile/replay\nand receives a corrected imported audit; twenty other targets receive all three stages.')
replace('from accepted_phase import AcceptedPhase',
        'from accepted_phase import AcceptedPhase\nfrom prior_compile_replay import PriorCompileReplay, PARTIAL_MODULE')
replace('class Gate(ArtifactRuntime, AcceptedObjects, AcceptedResearch, AcceptedPhase):',
        'class Gate(ArtifactRuntime, AcceptedObjects, AcceptedResearch, AcceptedPhase, PriorCompileReplay):')
replace("'proof_module_compilations': 0, 'prior_compilations_reused': 0,",
        "'proof_module_compilations': 0, 'prior_compilations_reused': 0,\n            'partial_compilations_reused': 0, 'partial_replays_reused': 0,")
replace("'p196-r13-fourteenth-following-provenance-v2'", "'p196-r13-fourteenth-audit-continuation-v3'")
replace("'serotine13-fourteenth-following-provenance.yml'", "'serotine13-fourteenth-audit-continuation.yml'")
replace('        self.check_prior_restoration_failure()',
        '        self.check_prior_compile_replay()\n        self.check_prior_restoration_failure()')
replace("            require(row['compile_mode'] == 'fresh_compile', 'only twenty-one new mathematical targets')",
        "            expected_mode = 'reuse_prior_compile_replay' if module == PARTIAL_MODULE else 'fresh_compile'\n            require(row['compile_mode'] == expected_mode, 'one audit-only target and twenty fresh targets')")
replace("        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])",
        "        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])\n        reference = self.prior_audit_pins")
replace("            require(self.p[key] == original[key], 'unchanged mathematical/native input: ' + key)",
        "            require(reference[key] == original[key], 'unchanged original mathematical/native input: ' + key)")
replace("                require(self.p['prepared_files'].get(name) == identity,\n                        'unchanged original frozen mathematical and helper input: ' + name)",
        "                require(reference['prepared_files'].get(name) == identity,\n                        'unchanged original frozen mathematical and helper input: ' + name)")
replace("                     'compile_mode': 'fresh_compile', 'status': 'STARTING'}",
        "                     'compile_mode': row['compile_mode'], 'status': 'STARTING'}")
start = s.index("            self.run_native(label + '_compile'")
end = s.index("            audit = audits /", start)
fresh = s[start:end]
branch = '''            if module == PARTIAL_MODULE:
                require(index == 0 and self.report['native_processes_started'] == 0,
                        'complete the pending first audit before other targets')
                object_hash = self.p['prior_compile_replay']['object_sha256']
                require(file_sha(self.prior_partial_object) == object_hash,
                        'unchanged original passed compilation/replay object before reuse')
                shutil.copyfile(self.prior_partial_object, obj)
                require(obj.is_file() and not obj.is_symlink() and file_sha(obj) == object_hash and
                        file_sha(source) == row['source_sha256'], 'regular identical restored target')
                saved_object = saved / obj.relative_to(self.new_root)
                saved_object.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(obj, saved_object)
                state.update(compile_status='PRIOR_FRESH_COMPILE_PASSED',
                    replay_status='PRIOR_OFFICIAL_REPLAY_PASSED', restored_object_sha256=object_hash,
                    prior_native_stage_evidence=self.report['prior_partial_native_stage_evidence'],
                    current_compile_processes=0, current_replay_processes=0)
                self.save()
            else:
'''
s = s[:start] + branch + ''.join('    ' + line if line.strip() else line for line in fresh.splitlines(keepends=True)) + s[end:]
replace("            state.update(status='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED',\n                         object_sha256_after_audit=object_hash, axioms=findings, same_object=True)",
        "            status = ('PRIOR_COMPILE_REPLAY_WITH_FRESH_IMPORTED_AUDIT_PASSED'\n                      if module == PARTIAL_MODULE else 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED')\n            state.update(status=status, object_sha256_after_audit=object_hash,\n                         axioms=findings, same_object=True,\n                         current_native_stages=1 if module == PARTIAL_MODULE else 3)")
replace("        require(self.report['proof_module_compilations'] == 21 and\n                self.report['mathematical_module_replays'] == 21 and\n                self.report['imported_audit_compilations'] == 21 and\n                self.report['native_processes_started'] == 63, 'all63 new native stages completed')",
        "        require(self.report['proof_module_compilations'] == 20 and\n                self.report['mathematical_module_replays'] == 20 and\n                self.report['imported_audit_compilations'] == 21 and\n                self.report['native_processes_started'] == 61 and\n                self.report['partial_compilations_reused'] == self.report['partial_replays_reused'] == 1,\n                'all61 pending native stages completed, two successful stages reused without repetition')")
replace('            gate.restore_accepted_phase()\n            gate.check_closure(use_restored=True)',
        '            gate.restore_accepted_phase()\n            gate.restore_prior_compile_replay()\n            gate.check_closure(use_restored=True)')
ast.parse(s)
(GATE / 'runner.py').write_text(s)
(CI / 'runner.diff').write_text(''.join(difflib.unified_diff(
    (FROZEN / 'runner.py').read_text().splitlines(keepends=True), s.splitlines(keepends=True),
    fromfile='original_run51691883935/runner.py', tofile='selective_audit_continuation_v3/runner.py')))
p['prepared_files'] = {f.relative_to(GATE).as_posix(): sha(f.read_bytes())
    for f in sorted(GATE.rglob('*')) if f.is_file() and f.relative_to(GATE).as_posix() != 'pins.json'
    and '__pycache__' not in f.parts}
save(GATE / 'pins.json', p)
for name in ['root_original_partial_review.json', 'root_original_partial_review.py',
             'partial_compile_replay.json', 'evidence_review.json', 'publication_readback.json']:
    if (ACTUAL / name).exists(): shutil.copyfile(ACTUAL / name, CI / ('original_' + name))
for name in ['repair_receipt.json', 'root_alpha_review.json', 'root_alpha_review.py', 'publication_receipt.json']:
    if (REPAIR / name).exists(): shutil.copyfile(REPAIR / name, CI / ('alpha_' + name))
for path in sorted(REPAIR.rglob('*.diff')):
    shutil.copyfile(path, CI / path.name)
assert all((GATE / row['source_file']).read_bytes() == (FROZEN / row['source_file']).read_bytes()
           for row in p['modules'])
assert all((GATE / name).read_bytes() == (FROZEN / name).read_bytes()
           for name in ['accepted_objects.py', 'accepted_research.py', 'accepted_phase.py', 'runtime_reuse.py'])
old_ast, new_ast = ast.parse((FROZEN / 'runner.py').read_text()), ast.parse(s)
def functions(tree):
    return {n.name: ast.dump(n, include_attributes=False) for n in ast.walk(tree)
            if isinstance(n, ast.FunctionDef)}
before, after = functions(old_ast), functions(new_ast)
unchanged = ['utc_now', 'imports', 'parse_axioms', 'save', 'source_file', 'restore_accepted_phase',
             'check_closure', 'parse_axioms_text', 'dedup', 'artifact_path', 'run_native']
assert all(before[name] == after[name] for name in unchanged)
save(CI / 'source_delta_receipt.json', dict(status='SOURCE_ONLY_SELECTIVE_CONTINUATION_PREPARED',
    unchanged_function_asts=unchanged, all_21_proof_sources_unchanged=True,
    unchanged_audits=19, alpha_renamed_audits=2, endpoints=43, fresh_native_stages=61,
    reused_prior_compile_replay_stages=2, accepted_dependencies=[93, 68, 7, 1],
    native_processes=0, ref_mutations=0, runner_sha256=sha(s.encode()),
    helper_sha256=sha((GATE / 'prior_compile_replay.py').read_bytes()),
    pins_sha256=sha((GATE / 'pins.json').read_bytes()), prepared_files=len(p['prepared_files'])))
print((CI / 'source_delta_receipt.json').read_text())
