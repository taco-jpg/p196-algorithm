"""Independent data-only review of the original run51687877016 artifact."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re, zipfile

root = Path(__file__).resolve().parent
evidence = root / 'evidence'
sha = lambda data: hashlib.sha256(data).hexdigest()
read = lambda path: json.loads(path.read_text())
receipt = read(evidence / 'receipt.json')
pins = read(evidence / 'pins.json')
tuples = read(root / 'accepted_tuples.json')
run = read(root / 'run_metadata.json')
jobs = read(root / 'jobs_metadata.json')
artifacts = read(root / 'artifact_metadata.json')
archive = root / 'artifact17808889374.zip'
commit = '307012d356dcc7eb995304d042780c2db94dea7a'
assert run['id'] == 51687877016 and run['head_sha'] == commit
assert run['status'] == 'completed' and run['conclusion'] == 'success'
assert run['run_attempt'] == 1
assert len(jobs) == 1 and jobs[0]['id'] == 159778817490
assert jobs[0]['run_id'] == run['id'] and jobs[0]['conclusion'] == 'success'
artifact = next(a for a in artifacts if a['id'] == 17808889374)
assert archive.stat().st_size == artifact['size_in_bytes'] == 5025340
assert sha(archive.read_bytes()) == '52a7c20dd2f944b0c14515a615cf88add4451c2b15cb751b1790fcbac5abddc2'
assert artifact['digest'] == 'sha256:' + sha(archive.read_bytes())
assert artifact['workflow_run']['id'] == run['id']
assert artifact['workflow_run']['head_sha'] == commit
with zipfile.ZipFile(archive) as z:
    names = [n for n in z.namelist() if not n.endswith('/')]
    assert len(names) == len(set(names))
    extraction = read(root / 'extraction_receipt.json')
    extracted = {row['path']: row for row in extraction['members']}
    assert set(names) == set(extracted)
    for name in names:
        assert not Path(name).is_absolute() and '..' not in Path(name).parts
        raw = z.read(name)
        assert sha(raw) == extracted[name]['sha256']
        assert len(raw) == extracted[name]['bytes']
        if extracted[name]['extracted']:
            assert (evidence / name).read_bytes() == raw, name

assert receipt['workflow_commit'] == commit
assert str(receipt['workflow_run']) == str(run['id'])
assert receipt['status'] == 'THIRTEENTH_PROFILES_RESIDUE_AND_CONTROL_GATES_PASSED'
assert sha((evidence / 'receipt.json').read_bytes()) == 'eba14df2e4f039b6b99945b5d1a298829d54d14a60566054020148922e32b0be'
assert sha((evidence / 'pins.json').read_bytes()) == receipt['pins_sha256'] == '8efc5d80b576dea0aacbf545206303d03239bc59df925209d5abebf4a5f9efe2'
assert sha((evidence / 'frozen_packet/runner.py').read_bytes()) == receipt['runner_sha256'] == '12c2a46a3621a79d73ecfef06ea953b87ebadf011d3f211390ab9dd607c27be4'
assert not pins['preparation_hold']
assert len(pins['modules']) == len(receipt['modules']) == len(tuples['modules']) == 12
assert len(receipt['steps']) == receipt['native_processes_started'] == 36
assert receipt['audited_declaration_count'] == 50
for key in ['dependency_proof_compilations', 'dependency_replays',
            'accepted_phase_native_stages_repeated',
            'accepted_research_native_stages_repeated',
            'accepted_signature_native_stages_repeated']:
    assert receipt[key] == 0, key
for key in ['p196_proved_or_disproved', 'canonical_whole_project_pass',
            'complete_certificate_verified', 'twelfth_exclusion_claimed']:
    assert not receipt[key], key
runtime = receipt['runtime_reuse']
assert not runtime['runtime_rebuilt'] and not runtime['checker_rebuilt']
assert runtime['compiler_sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert runtime['checker_sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'

pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
findings = []
for i, (pin, module, accepted) in enumerate(zip(pins['modules'], receipt['modules'], tuples['modules'])):
    name = pin['module']
    assert name == module['module'] == accepted['module']
    assert module['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
    assert module['compile_status'] == 'FRESH_COMPILE_PASSED'
    source = evidence / accepted['source_file_in_artifact']
    obj = evidence / accepted['object_file_in_artifact']
    audit = evidence / accepted['audit_file_in_artifact']
    assert sha(source.read_bytes()) == pin['source_sha256'] == module['source_sha256'] == accepted['source_sha256']
    assert source.stat().st_size == pin['source_bytes'] == accepted['source_bytes']
    object_hash = sha(obj.read_bytes())
    assert obj.stat().st_size == accepted['object_bytes']
    assert module['same_object']
    assert object_hash == module['object_sha256_before_replay'] == module['object_sha256_after_replay'] == module['object_sha256_after_audit'] == accepted['object_sha256']
    assert sha(audit.read_bytes()) == pin['audit_sha256'] == accepted['audit_sha256']
    assert audit.stat().st_size == pin['audit_bytes'] == accepted['audit_bytes']
    assert len(re.findall(r'^example\b', audit.read_text(), re.M)) == pin['typed_examples'] == len(pin['audited_endpoints'])
    printed = re.findall(r'^#print axioms\s+(\S+)\s*$', audit.read_text(), re.M)
    assert printed == pin['audited_endpoints'] == accepted['audited_endpoints']
    steps = receipt['steps'][3*i:3*i+3]
    assert steps == accepted['original_steps']
    for kind, step in zip(['compile', 'replay', 'imported_audit'], steps):
        assert step['label'] == f'{i:02}_{name}_{kind}'
        assert step['exit'] == 0 and step['status'] == 'PASSED' and not step['wall_timeout']
        assert step['limits'] == pins['resource_limits']
        assert sha((evidence / 'logs' / (step['label']+'.log')).read_bytes()) == step['log_sha256']
        assert step['environment']['LEAN_NUM_THREADS'] == '1'
    assert '-DwarningAsError=true' in steps[0]['command']
    assert steps[0]['command'][steps[0]['command'].index('-o') + 1].endswith('/'+name.replace('.', '/')+'.olean')
    assert steps[1]['command'][-1] == name and steps[1]['command'][0].endswith('/lean4checker')
    assert '-DwarningAsError=true' in steps[2]['command']
    text = (evidence / 'logs' / (steps[2]['label']+'.log')).read_text()
    assert not pattern.sub('', text).strip()
    matches = list(pattern.finditer(text))
    assert len(matches) == len({m[1] for m in matches}) == pin['typed_examples']
    ax = {m[1]: [a.strip() for a in (m[2] or '').split(',') if a.strip()] for m in matches}
    assert ax == module['axioms'] == accepted['axioms']
    assert set(ax) == set(pin['audited_endpoints'])
    assert all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in ax.values())
    findings.append({'module': name, 'source_sha256': pin['source_sha256'],
                     'object_sha256': object_hash, 'audit_sha256': pin['audit_sha256'],
                     'full_type_endpoints': len(ax), 'three_original_native_stages': 'PASSED'})
assert sum(x['full_type_endpoints'] for x in findings) == 50
review = {
    'status': 'ROOT_ORIGINAL_ARTIFACT_ACCEPTANCE_REVIEW_PASSED',
    'reviewed_at_utc': datetime.now(timezone.utc).isoformat(),
    'scope': 'Independent data-only comparison of original archive, release pins, raw logs, same-object hashes, and complete imported type audits.',
    'original_run': run['id'], 'original_job': jobs[0]['id'], 'source_commit': commit,
    'artifact_id': artifact['id'], 'artifact_sha256': sha(archive.read_bytes()),
    'raw_receipt_sha256': sha((evidence / 'receipt.json').read_bytes()),
    'accepted_tuples_sha256': sha((root / 'accepted_tuples.json').read_bytes()),
    'module_count': 12, 'original_native_stages': 36, 'full_type_endpoints': 50,
    'local_native_processes': 0, 'accepted_stages_repeated': 0,
    'axiom_output_wraps_handled': True, 'modules': findings,
    'limits': 'This accepts only the twelve named mathematical modules; no P196 decision, complete certificate, or whole-project pass is asserted.'
}
out = root / 'root_original_acceptance_review.json'
out.write_text(json.dumps(review, indent=2)+'\n')
print(json.dumps({'status': review['status'], 'review_sha256': sha(out.read_bytes()),
                  'modules': 12, 'endpoints': 50, 'local_native_processes': 0}))
