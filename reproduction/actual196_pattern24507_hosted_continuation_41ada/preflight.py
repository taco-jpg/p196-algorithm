#!/usr/bin/env python3
"""Bind one hosted continuation to its reviewed immutable source/runtime packet."""
import hashlib
import json
import os
from pathlib import Path
import subprocess


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def main():
    need(__debug__, 'Python optimization is forbidden')
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'No automatic job retry is authorized')
    root = Path(os.environ['GITHUB_WORKSPACE']).resolve()
    package = Path(__file__).resolve().parent
    dispatch = json.loads((package / 'dispatch.json').read_text())
    need(dispatch['status'] == 'READY_REVIEWED_SINGLE_HOSTED_CONTINUATION' and
         os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm' and
         os.environ.get('GITHUB_REF_NAME') == dispatch['branch'], 'Wrong continuation context')
    actual = subprocess.check_output(['git', 'rev-list', '--parents', '-n', '1', 'HEAD'],
                                     cwd=root, text=True).strip().split()
    need(len(actual) == 2 and actual[0] == os.environ['GITHUB_SHA'] and
         actual[1] == dispatch['expected_parent_commit'], 'Exact single-parent dispatch guard')
    plan_path = package / 'plan.json'
    need(sha(plan_path) == dispatch['plan_sha256'], 'Reviewed coordinator plan changed')
    plan = json.loads(plan_path.read_text())
    need(plan['bootstrap_commit'] == dispatch['expected_parent_commit'] and
         plan['source_preparation_commit'] == '360d3b448a258ae378a8e8f38fe896f4e3861bb9' and
         plan['first_missing_target'] == 'Pattern24507Instances.Part022' and
         plan['existing_completed_parts'] == list(range(22)) and
         plan['new_parts'] == list(range(23, 226)), 'Proof boundary changed')
    need(plan['address_space_limit_bytes'] == 8 * 1024**3 and
         plan['timeout_per_proof_stage_seconds'] == 1200 and
         plan['new_native_solver_calls'] == 0 and plan['old_dependency_replays'] == 0,
         'Original execution limits changed')
    for name, pin in plan['files'].items():
        path = package / name
        need(path.is_file() and path.stat().st_size == pin['bytes'] and
             sha(path) == pin['sha256'], 'Frozen coordinator file changed: ' + name)
    workflow = root / dispatch['workflow_path']
    need(sha(workflow) == dispatch['workflow_sha256'], 'Reviewed workflow changed')
    review_path = package / 'independent_review.json'
    need(sha(review_path) == dispatch['independent_review_sha256'], 'Independent review changed')
    review = json.loads(review_path.read_text())
    need(review['status'] == 'PASS_HOSTED_PATTERN24507_CONTINUATION_PACKET' and
         review['plan_sha256'] == dispatch['plan_sha256'] and
         review['workflow_sha256'] == dispatch['workflow_sha256'], 'Review is not bound to this packet')
    bootstrap = root / plan['bootstrap_path']
    need(sha(bootstrap / 'package_manifest.json') == plan['bootstrap_manifest_sha256'],
         'Frozen restoration package changed')
    inventory = json.loads((bootstrap / 'package_manifest.json').read_text())
    for row in inventory['files']:
        path = bootstrap / row['path']
        need(path.is_file() and path.stat().st_size == row['bytes'] and
             sha(path) == row['sha256'], 'Bootstrap archive/helper differs')
    need(not Path('/workspace/scratch/41adaf5a294f').exists() and
         not Path('/workspace/scratch/ffba608bf883/native_runtime').exists(),
         'Fresh restored roots required')
    receipt = Path(os.environ['RUNNER_TEMP']) / 'pattern24507_preflight.json'
    need(not receipt.exists(), 'Preserve original preflight receipt')
    receipt.write_text(json.dumps({'status': 'PASS_EXACT_HOSTED_CONTINUATION_PACKET',
                                  'commit': actual[0], 'parent': actual[1],
                                  'plan_sha256': dispatch['plan_sha256'],
                                  'workflow_sha256': dispatch['workflow_sha256'],
                                  'Lean_invocations': 0}, indent=2) + '\n')
    print('PASS_EXACT_HOSTED_CONTINUATION_PACKET')


if __name__ == '__main__':
    main()
