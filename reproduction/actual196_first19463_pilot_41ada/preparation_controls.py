#!/usr/bin/env python3
"""Small first-pilot file/guard controls; no compiler or proof process."""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

PACKAGE = Path(__file__).resolve().parent


def need(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    output = PACKAGE / 'preparation_controls.json'
    need(not output.exists(), 'Use the retained completed controls')
    names = ['run_pilot.py', 'preflight.py', 'download_bootstrap_artifacts.py', 'make_plan.py']
    for name in names:
        ast.parse((PACKAGE / name).read_text())
    import yaml
    workflow = yaml.safe_load((PACKAGE / 'workflow_draft.yml').read_text())
    steps = workflow['jobs']['pilot']['steps']
    shells = [step['run'] for step in steps if 'run' in step]
    for shell in shells:
        subprocess.run(['bash', '-n'], input=shell, text=True, check=True)
    spec = importlib.util.spec_from_file_location('pilot_file_controls_only', PACKAGE / 'run_pilot.py')
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    cases = []
    def reject(name, fn):
        try:
            fn()
        except (ValueError, FileNotFoundError):
            cases.append({'case': name, 'status': 'REJECTED'})
        else:
            raise RuntimeError('Invalid file guard accepted: ' + name)
    with tempfile.TemporaryDirectory(prefix='p196_first19463_pilot_controls_') as directory:
        root = Path(directory)
        source = root / 'source'
        source.write_bytes(b'exact saved bytes\n')
        row = {'path': 'source', 'bytes': source.stat().st_size, 'sha256': helper.digest(source)}
        need(helper.bound(root, row) == source, 'Exact bound failed')
        cases.append({'case': 'exact_file_identity', 'status': 'PASS'})
        reject('wrong_hash', lambda: helper.bound(root, dict(row, sha256='0'*64)))
        reject('wrong_size', lambda: helper.bound(root, dict(row, bytes=row['bytes']+1)))
        reject('parent_escape', lambda: helper.bound(root, dict(row, path='../source')))
        reject('absolute_path', lambda: helper.bound(root, dict(row, path=str(source))))
        alias = root / 'alias'
        alias.symlink_to(source)
        reject('symlink_payload', lambda: helper.bound(root, dict(row, path='alias')))
        target = root / 'target'
        helper.copy_exact(source, target)
        helper.copy_exact(source, target)
        need(target.read_bytes() == source.read_bytes(), 'Exact copy failed')
        cases.append({'case': 'identical_copy_reuse', 'status': 'PASS'})
        target.write_bytes(b'different')
        reject('different_existing_copy', lambda: helper.copy_exact(source, target))
        receipt = root / 'receipt.json'
        stages = []
        for stage in ['official_kernel_replay', 'imported_axiom_audit']:
            log = root / (stage + '.log')
            log.write_text('retained synthetic log\n')
            stages.append({'stage': stage, 'returncode': 0, 'log_sha256': helper.digest(log)})
        helper.check_completed_steps(receipt, {'steps': stages})
        cases.append({'case': 'exact_retained_step_logs', 'status': 'PASS'})
        reject('stage_order', lambda: helper.check_completed_steps(receipt, {'steps': list(reversed(stages))}))
        (root / 'official_kernel_replay.log').write_text('changed')
        reject('changed_retained_step_log', lambda: helper.check_completed_steps(receipt, {'steps': stages}))
        old = os.environ.get('GITHUB_ACTIONS')
        argv = sys.argv
        try:
            os.environ['GITHUB_ACTIONS'] = 'false'
            sys.argv = ['run_pilot.py', '--review', str(root/'absent_review'), '--dispatch', str(root/'absent_dispatch')]
            reject('non_hosted_context_before_artifact_or_native_access', helper.main)
        finally:
            sys.argv = argv
            if old is None:
                os.environ.pop('GITHUB_ACTIONS', None)
            else:
                os.environ['GITHUB_ACTIONS'] = old
    need(len(cases) == 12, 'Exact bounded control count')
    result = {'status': 'PASS_SOURCE_SYNTAX_AND_TWELVE_FILE_GUARD_CONTROLS',
              'runner_sha256': helper.digest(PACKAGE/'run_pilot.py'),
              'preflight_sha256': helper.digest(PACKAGE/'preflight.py'),
              'workflow_sha256': helper.digest(PACKAGE/'workflow_draft.yml'),
              'controls_source_sha256': helper.digest(Path(__file__)),
              'plan_sha256': helper.digest(PACKAGE/'pilot_plan.json'),
              'python_syntax_files': names, 'bash_blocks_parsed': len(shells),
              'cases': cases, 'compiler_invocations': 0, 'official_replays': 0,
              'RUP_checks': 0, 'solver_calls': 0, 'actual_bootstrap_invocations': 0,
              'scope': 'Synthetic file guards and source syntax only; no mathematical acceptance.'}
    with output.open('x') as handle:
        json.dump(result, handle, indent=2, sort_keys=True)
        handle.write('\n')
    print(json.dumps({'status': result['status'], 'cases': len(cases)}))


if __name__ == '__main__':
    main()
