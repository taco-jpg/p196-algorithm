#!/usr/bin/env python3
"""Check the immutable assembly packet before materializing any runtime."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    need(__debug__, 'Python optimization is forbidden')
    parser = argparse.ArgumentParser()
    parser.add_argument('--plan-sha256', required=True)
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and
         os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm' and
         os.environ.get('GITHUB_REF_NAME') == 'research/41ada-pattern24507-assembly',
         'Only the reviewed first assembly attempt is allowed')
    plan_path = package / 'assembly_plan.json'
    need(sha(plan_path) == args.plan_sha256, 'Frozen plan differs')
    plan = json.loads(plan_path.read_text())
    review_path, dispatch_path = package / 'independent_review.json', package / 'dispatch.json'
    review, dispatch = map(lambda p: json.loads(p.read_text()), [review_path, dispatch_path])
    parent = subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD'], text=True).strip()
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    need(head == os.environ.get('GITHUB_SHA') and len(parent.split()) == 1 and
         parent == plan['parent_commit'] == dispatch['parent_commit'] and
         plan['status'] == 'FROZEN_READY_ALL226_ACCEPTED', 'Exact complete source parent differs')
    need(dispatch['attempt'] == 1 and dispatch['branch'] == os.environ['GITHUB_REF_NAME'] and
         dispatch['plan_sha256'] == review['plan_sha256'] == args.plan_sha256 and
         dispatch['review_sha256'] == sha(review_path) and
         review['status'] == 'PASS_PATTERN24507_ASSEMBLY_HOSTED_PACKET' and
         review['endpoints'] == 68 and review['old_proof_replays'] == 0,
         'The exact independent review and dispatch are required')
    need(sha(package / 'run_assembly.py') == review['runner_sha256'] == dispatch['runner_sha256'],
         'Reviewed assembly coordinator differs')
    workflow = Path(plan['workflow_path'])
    need(sha(workflow) == dispatch['workflow_sha256'] == review['workflow_sha256'],
         'Reviewed workflow differs')
    for row in plan['files']:
        relative = Path(row['path'])
        need(not relative.is_absolute() and '..' not in relative.parts, 'Relative packet path required')
        path = package / relative
        need(path.is_file() and not path.is_symlink() and path.stat().st_size == row['bytes'] and
             sha(path) == row['sha256'], 'Exact packet file differs: ' + row['path'])
    bootstrap = Path(plan['bootstrap_package'])
    for row in plan['bootstrap_files']:
        relative = Path(row['path'])
        need(not relative.is_absolute() and '..' not in relative.parts, 'Relative bootstrap path required')
        path = bootstrap / relative
        need(path.is_file() and not path.is_symlink() and path.stat().st_size == row['bytes'] and
             sha(path) == row['sha256'], 'Original bootstrap payload differs')
    need(not Path('/workspace/scratch/41adaf5a294f').exists() and
         not Path('/workspace/scratch/ffba608bf883/native_runtime').exists(),
         'Preserve existing runtime or proof attempts; the hosted workspace must be fresh')
    result = {'status': 'READY_EXACT_ASSEMBLY_PACKET_NOT_A_PROOF',
              'plan_sha256': args.plan_sha256, 'review_sha256': sha(review_path),
              'dispatch_sha256': sha(dispatch_path), 'source_commit': head, 'parent_commit': parent,
              'new_module_count': 16, 'new_endpoints': 68, 'proof_executions': 0}
    target = package / 'preflight_receipt.json'
    with target.open('x') as handle:
        json.dump(result, handle, indent=2)
        handle.write('\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
