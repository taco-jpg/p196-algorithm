#!/usr/bin/env python3
"""Source and dispatch bindings before the two-module saved20289 first verification."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

PLAN_SHA = '09e81738344b0098c9ac4d3f8f782145783058e23ef1e1274054f5c9c6b6a672'
RUNNER_SHA = '5e4f156e24aec32f93486f0f83e4f08ac9f6484bf296dd36e4cf75f43fca0fec'
PARENT = 'bd813a009ba48b43310a428e26507a07291ec9c7'
BRANCH = 'research/41ada-saved20289'
MODULES = ['P196.FoldedDFAMonitor.Native22Refutation.SavedRup20289Literal', 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup20289Original']
WORKFLOW = '.github/workflows/research-41ada-saved20289.yml'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def main():
    need(__debug__, 'Python optimization is forbidden')
    p = Path(__file__).resolve().parent
    root = Path(os.environ['GITHUB_WORKSPACE'])
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and
         os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm' and
         os.environ.get('GITHUB_REF_NAME') == BRANCH, 'First reviewed hosted attempt required')
    need(digest(p/'gate_plan.json') == PLAN_SHA and digest(p/'run_gate.py') == RUNNER_SHA,
         'Frozen gate source or plan differs')
    plan = json.loads((p/'gate_plan.json').read_text())
    review = json.loads((p/'independent_review.json').read_text())
    dispatch = json.loads((p/'dispatch.json').read_text())
    workflow_sha = digest(root/WORKFLOW)
    need(review['status'] == 'PASS_SAVED20289_TWO_MODULE_HOSTED_PACKET' and
         review['plan_sha256'] == PLAN_SHA and review['runner_sha256'] == RUNNER_SHA and
         review['workflow_sha256'] == workflow_sha and review['modules'] == MODULES and
         review['endpoints'] == 6 and review['old_proof_replays'] == 0 and
         review['bootstrap_commit'] == PARENT, 'Exact independent packet review required')
    parent = subprocess.check_output(['git','show','-s','--format=%P','HEAD'], text=True).strip()
    head = subprocess.check_output(['git','rev-parse','HEAD'], text=True).strip()
    need(parent == PARENT and head == os.environ['GITHUB_SHA'] and
         dispatch['parent_commit'] == PARENT and dispatch['branch'] == BRANCH and
         dispatch['review_sha256'] == digest(p/'independent_review.json') and
         dispatch['runner_sha256'] == RUNNER_SHA and dispatch['plan_sha256'] == PLAN_SHA and
         dispatch['workflow_sha256'] == workflow_sha and dispatch['attempt'] == 1,
         'Single-parent first-dispatch identity differs')
    need(plan['owned_saved_action_ids'] == [20289] and plan['learned_indices'] == [826] and
         [row['module'] for row in plan['modules']] == MODULES and plan['endpoints'] == 6 and
         len(plan['accepted_imports']) == 47 and len(plan['all_source_pins']) == 39 and
         plan['old_proof_replays'] == 0 and plan['old_import_builds'] == 0 and
         plan['new_RUP_check'] is False and plan['new_shape_census'] is False and
         plan['new_solver_query'] is False, 'Exact single-action proof scope differs')
    for row in plan['files']:
        path = Path(row['path'])
        need(not path.is_absolute() and '..' not in path.parts, 'Relative payload path required')
        f=p/path
        need(f.is_file() and not f.is_symlink() and f.stat().st_size == row['bytes'] and
             digest(f) == row['sha256'], 'Frozen payload differs: '+str(path))
    source_review=json.loads((p/'reviews/source_independent_review.json').read_text())
    need('PASS' in source_review['status'], 'Independent mathematical source review missing')
    bootstrap=root/plan['bootstrap_package']
    need(digest(bootstrap/'plan.json') == plan['bootstrap_plan_sha256'] and
         digest(bootstrap/'restore_bootstrap.py') ==
         '130a4d29189ccb4cff8609a8d2d7a6bffdae80c9b6c038fa0177734cb1644aa5' and
         digest(p/'download_bootstrap_artifacts.py') ==
         '849c5af056ea3109434e10fc860ef4ce307191a27b0fc57034136f3a75a3955a',
         'Unchanged restoration and download helpers differ')
    print(json.dumps({'status':'PASS_FIRST_SAVED20289_DISPATCH_SOURCE_PREFLIGHT',
                      'source_commit':head,'parent_commit':parent,'plan_sha256':PLAN_SHA,
                      'new_modules':2,'new_endpoints':6,'protected_accepted_inputs':47,'logical_imports':37,
                      'proof_calls':0,'old_proof_replays':0},sort_keys=True))


if __name__ == '__main__':
    main()
