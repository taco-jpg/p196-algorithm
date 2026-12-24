#!/usr/bin/env python3
"""Read-only identity checks before restoration or any new native proof."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

PLAN_SHA = '8da500869ea4b376aad410faa70a0dfc1de3292e41e27435f2b921f04600b5bf'
BOOTSTRAP = 'bd813a009ba48b43310a428e26507a07291ec9c7'
BRANCH = 'research/41ada-first19463-pilot'
WORKFLOW = '.github/workflows/research-41ada-first19463-pilot.yml'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def main():
    need(__debug__, 'Optimized Python is unsupported')
    package = Path(__file__).resolve().parent
    root = Path(os.environ['GITHUB_WORKSPACE']).resolve()
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm' and
         os.environ.get('GITHUB_REF_NAME') == BRANCH and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'Exact first hosted pilot required')
    dispatch = json.loads((package / 'dispatch.json').read_text())
    need(dispatch['status'] == 'READY_REVIEWED_FIRST19463_TWO_MODULE_PILOT' and
         dispatch['branch'] == BRANCH and dispatch['attempt'] == 1 and
         dispatch['parent_commit'] == BOOTSTRAP, 'Dispatch scope differs')
    git = subprocess.check_output(['git', 'rev-list', '--parents', '-n', '1', 'HEAD'],
                                  cwd=root, text=True).strip().split()
    need(git == [os.environ['GITHUB_SHA'], BOOTSTRAP], 'Exact single-parent first dispatch required')
    review_path = package / 'independent_review.json'
    need(sha(review_path) == dispatch['review_sha256'], 'Independent review differs')
    review = json.loads(review_path.read_text())
    need(review['status'] == 'PASS_FIRST19463_TWO_MODULE_PILOT' and
         review['plan_sha256'] == dispatch['plan_sha256'] == PLAN_SHA and
         review['runner_sha256'] == dispatch['runner_sha256'] == sha(package / 'run_pilot.py') and
         review['workflow_sha256'] == dispatch['workflow_sha256'] == sha(root / WORKFLOW) and
         review['package_manifest_sha256'] == dispatch['package_manifest_sha256'] ==
         sha(package / 'package_manifest.json'), 'Exact reviewed source/workflow binding differs')
    need(sha(package / 'pilot_plan.json') == PLAN_SHA, 'Original two-source plan differs')
    manifest = json.loads((package / 'package_manifest.json').read_text())
    for row in manifest['files']:
        relative = Path(row['path'])
        need(not relative.is_absolute() and '..' not in relative.parts, 'Relative packet path required')
        path = package / relative
        need(path.is_file() and not path.is_symlink() and path.stat().st_size == row['bytes'] and
             sha(path) == row['sha256'], 'Frozen pilot payload differs: ' + str(relative))
    bootstrap = root / 'reproduction/actual196_pattern24507_bootstrap_41ada'
    need(sha(bootstrap / 'package_manifest.json') ==
         'bee9c44557f71653098a5a20b6563d2cd9bfa70c41586c0f78a02c943d0bb059',
         'Reviewed restoration package differs')
    inventory = json.loads((bootstrap / 'package_manifest.json').read_text())
    for row in inventory['files']:
        path = bootstrap / row['path']
        need(path.is_file() and path.stat().st_size == row['bytes'] and
             sha(path) == row['sha256'], 'Frozen restoration payload differs')
    need(not Path('/workspace/scratch/41adaf5a294f').exists() and
         not Path('/workspace/scratch/ffba608bf883/native_runtime').exists(),
         'Fresh isolated hosted roots required')
    output = Path(os.environ['RUNNER_TEMP']) / 'first19463_pilot_preflight.json'
    with output.open('x') as handle:
        json.dump({'status': 'PASS_EXACT_REVIEWED_FIRST19463_PILOT_PREPARATION',
                   'source_commit': git[0], 'parent_commit': git[1],
                   'plan_sha256': PLAN_SHA, 'workflow_sha256': dispatch['workflow_sha256'],
                   'native_invocations': 0}, handle, indent=2)
        handle.write('\n')


if __name__ == '__main__':
    main()
