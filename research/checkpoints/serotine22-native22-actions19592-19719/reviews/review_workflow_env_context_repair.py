"""Independent source-only audit of the narrow hosted workflow repair."""
import hashlib
import json
from pathlib import Path
import yaml

B = Path(__file__).resolve().parents[1]
OLD = B / 'history/hosted51655302487_workflow_validation'
CONTROL = B / 'isolated_ci'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
old_file = OLD / 'workflow_before.yml'
new_file = CONTROL / 'workflow.yml'
assert sha(old_file) == '217fd4e6716d72197c44f7307c17ebf8d19136d5ab908c198d64dd4b87f52c00'
assert sha(new_file) == '335a0f55b300b40f0787d83ef78c6ba8f95fcd6f6560e0b358088cb429e0a95e'
old_text, new_text = old_file.read_text(), new_file.read_text()
removed = ('      P196_CI_WORK: ${{ runner.temp }}/p196-r22-isolated-work\n'
           '      P196_CI_RESULTS: ${{ runner.temp }}/p196-r22-isolated-results\n')
inserted = ('      - name: Initialize isolated directories\n'
            '        shell: bash\n'
            '        run: |\n'
            '          printf \'P196_CI_WORK=%s\\n\' "$RUNNER_TEMP/p196-r22-isolated-work" >> "$GITHUB_ENV"\n'
            '          printf \'P196_CI_RESULTS=%s\\n\' "$RUNNER_TEMP/p196-r22-isolated-results" >> "$GITHUB_ENV"\n'
            '          mkdir -p "$RUNNER_TEMP/p196-r22-isolated-results"\n')
assert old_text.count(removed) == 1
assert new_text == old_text.replace(removed, '').replace('    steps:\n', '    steps:\n' + inserted, 1)
old = yaml.load(old_text, Loader=yaml.BaseLoader)
new = yaml.load(new_text, Loader=yaml.BaseLoader)
job_old = old['jobs']['verify-frozen-targets']
job_new = new['jobs']['verify-frozen-targets']
assert len(job_old['steps']) == 5 and len(job_new['steps']) == 6
assert job_new['steps'][1:] == job_old['steps']
assert all('runner.' not in value for value in job_new['env'].values())
assert job_new['steps'][0]['shell'] == 'bash'
assert '$P196_CI_WORK' not in job_new['steps'][0]['run']
assert '$P196_CI_RESULTS' not in job_new['steps'][0]['run']
assert new['permissions'] == old['permissions']
assert new['on'] == old['on'] and new['concurrency'] == old['concurrency']
old_manifest_file = OLD / 'controls_manifest_before.json'
new_manifest_file = CONTROL / 'controls_manifest.json'
assert sha(old_manifest_file) == '39c92b99c9a7f21ac09ff9fd961becb5cb4210bcba97e8c43d7f2b2837595e9f'
assert sha(new_manifest_file) == '713bb3357d6667185c3977011b737038bb9ad2e9ecd14cce8509c1ddec5a8c4d'
before = json.loads(old_manifest_file.read_text())
after = json.loads(new_manifest_file.read_text())
assert before.keys() == after.keys()
assert [name for name in after if before[name] != after[name]] == ['workflow.yml']
for name, digest in after.items():
    assert sha(CONTROL / name) == digest, name
assert sha(CONTROL / 'run_gate.py') == '9877c0ab9dcc3bef2da7472f00a81a755ba972ff488f98e61c63770d4779f6c6'
assert sha(CONTROL / 'plan.json') == '62dfac4fff4ed2d155eaddd2fcf661f58cfeec02daf9ab50e3fb2dc7d181ca32'
attempt = B / 'ci_attempts/run51655302487'
run = json.loads((attempt / 'run.json').read_text())
jobs = json.loads((attempt / 'jobs.json').read_text())
checks = json.loads((attempt / 'check_runs.json').read_text())
assert run['id'] == 51655302487 and run['head_sha'] == '9d79590d7e7da59ab2e36e3ca7f1185980712020'
assert run['status'] == 'completed' and run['conclusion'] == 'failure'
assert jobs == {'total_count': 0, 'jobs': []}
assert checks == {'total_count': 0, 'check_runs': []}
report = {
    'schema': 'p196-r22-workflow-context-repair-independent-review-v1',
    'status': 'PASS_NARROW_SOURCE_REVIEW',
    'old_workflow_sha256': sha(old_file), 'new_workflow_sha256': sha(new_file),
    'old_controls_manifest_sha256': sha(old_manifest_file),
    'new_controls_manifest_sha256': sha(new_manifest_file),
    'only_controlled_source_changed': 'workflow.yml',
    'controlled_files_checked': len(after),
    'exact_byte_delta': 'Remove exactly two job-level runner.temp environment assignments; prepend exactly one shell initialization step.',
    'original_steps_unchanged': 5, 'new_step_count': 6,
    'initialization_contract': [
        'RUNNER_TEMP is evaluated by the first bash step after a runner exists.',
        'Both task paths are appended to GITHUB_ENV for subsequent steps.',
        'The first step creates the result directory using RUNNER_TEMP directly; it does not assume the newly exported values are visible within that same step.',
        'Existing restore, proof, audit and artifact steps are byte-for-byte unchanged.',
    ],
    'unchanged_runner_sha256': sha(CONTROL / 'run_gate.py'),
    'unchanged_plan_sha256': sha(CONTROL / 'plan.json'),
    'target_source_sha256': '422e2fa46bb3436120d04f7ce8581e4d044e7500cb375de4e889a1fe050ea276',
    'target_actions': 92, 'target_endpoints': 276,
    'primary_references_independently_read': [
        {'url': 'https://docs.github.com/en/actions/reference/workflows-and-actions/contexts#context-availability',
         'source_ref': 'turn248605531view0',
         'finding': 'The documented job env context set omits runner; the step env/run sets include it.'},
        {'url': 'https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-commands#setting-an-environment-variable',
         'source_ref': 'turn412119818view0',
         'finding': 'GITHUB_ENV exports values to subsequent steps, not the writing step itself.'},
    ],
    'actual_failed_attempt': {
        'run_id': run['id'], 'commit': run['head_sha'], 'status': run['status'],
        'conclusion': run['conclusion'], 'observed_jobs': 0, 'observed_check_runs': 0,
        'retained_evidence': {n: sha(attempt / n) for n in ['run.json', 'jobs.json', 'check_runs.json']},
        'qualification': 'No exact validation diagnostic was retrieved. The zero-job failure is consistent with the independently documented source defect; no diagnostic quote or exclusive causal claim is made.',
    },
    'blocking_findings': [],
    'validation_scope': 'Exact text delta, parsed YAML structure, manifest identities and documented context contract only. This is not hosted validation or Lean acceptance.',
    'new_native_calls': 0, 'new_CI_runs': 0, 'new_remote_mutations': 0,
    'review_code_sha256': sha(__file__),
}
output = B / 'reviews/workflow_env_context_repair_independent_review.json'
output.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'path': str(output), 'sha256': sha(output), 'new_native_calls': 0}))
