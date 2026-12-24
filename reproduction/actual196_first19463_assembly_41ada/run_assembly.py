#!/usr/bin/env python3
"""First bounded gates for the fifteen frozen assembly modules only."""
import argparse
import contextlib
import ctypes
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/41adaf5a294f')
DELTA = ROOT / 'post_v13_defect_delta'
BASE = DELTA / 'local_lean'
OUT = ROOT / 'post_v13_defect_delta/first_pattern19463_instances/hosted_assembly_result'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
DECL = 'Agent104.DFASafety.Native22Refutation.'
MODULES = [PREFIX + f'FirstPattern19463Instances.Groups.Group{i:03d}' for i in range(14)] + [
    PREFIX + 'FirstPattern19463Instances.Family']
PHASES = [(0, 0), (1, 7), (8, 13), (14, 14)]
BRANCH = 'research/41ada-first19463-assembly'
SYSROOT = '/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain'
SUPPORT_SHA = '05606e2e02b885a3daf78f2ddf57ea28bf90c2574d0a110ad4860ae5debb684a'
COMPILE_SHA = '6ee27e9c234503df175b952861ae528f1b2b3b89b6dadf0afe4766c3976a045d'
REPLAY_SHA = '623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def load_module(name, path, expected):
    need(digest(path) == expected, 'Pinned helper differs: ' + path.name)
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def source_closure():
    found, pending = {}, [MODULES[-1]]
    while pending:
        module = pending.pop()
        if module in found:
            continue
        path = BASE.joinpath(*module.split('.')).with_suffix('.lean')
        found[module] = digest(path)
        for line in path.read_text().splitlines():
            if line.startswith('import '):
                pending.extend(n for n in line[7:].split() if n.startswith('P196.'))
    return found


def main():
    need(__debug__, 'Python optimization is forbidden')
    parser = argparse.ArgumentParser()
    parser.add_argument('--plan-sha256', required=True)
    parser.add_argument('--review', type=Path, required=True)
    parser.add_argument('--dispatch', type=Path, required=True)
    parser.add_argument('--first', type=int, required=True)
    parser.add_argument('--last', type=int, required=True)
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    plan_path = package / 'assembly_plan.json'
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and
         os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm' and
         os.environ.get('GITHUB_REF_NAME') == BRANCH and
         os.environ.get('LEAN_SYSROOT') == SYSROOT, 'First reviewed hosted attempt is required')
    need((args.first, args.last) in PHASES and digest(plan_path) == args.plan_sha256,
         'Frozen assembly phase or plan differs')
    support = load_module('unchanged_first_pilot_support', package / 'pilot_support.py', SUPPORT_SHA)
    plan, review, dispatch = map(support.read_json, [plan_path, args.review, args.dispatch])
    need(plan['status'] == 'FROZEN_READY_ALL211_ACCEPTED' and
         [r['module'] for r in plan['modules']] == MODULES and plan['endpoints'] == 64 and
         len(plan['accepted_imports']) == 253 and len(plan['all_source_pins']) == 268,
         'Exactly fifteen new modules and all original imports are required')
    need(review['status'] == 'PASS_FIRST19463_ASSEMBLY_HOSTED_PACKET' and
         review['plan_sha256'] == args.plan_sha256 and
         review['runner_sha256'] == digest(Path(__file__)) and
         review['modules'] == MODULES and review['endpoints'] == 64 and
         review['old_proof_replays'] == 0, 'Exact independent review is required')
    parent = subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD'], text=True).strip()
    need(len(parent.split()) == 1 and parent == dispatch['parent_commit'] == plan['parent_commit'] and
         dispatch['branch'] == BRANCH and dispatch['attempt'] == 1 and
         dispatch['review_sha256'] == digest(args.review) and
         dispatch['plan_sha256'] == args.plan_sha256 and
         dispatch['runner_sha256'] == digest(Path(__file__)), 'Single-parent dispatch differs')
    restored = support.read_json(OUT / 'import_restoration.json')
    need(restored['status'] == 'READY_ALL211_ACCEPTED_PARTS_NOT_A_NEW_PROOF' and
         restored['plan_sha256'] == args.plan_sha256 and
         restored['accepted_imports'] == plan['accepted_imports'] and
         restored['project_compilations'] == restored['official_replays'] == restored['axiom_audits'] == 0,
         'Complete unchanged accepted-input restoration is required')
    compile_helper = DELTA / 'run_local_new_module.py'
    replay_helper = DELTA / 'run_first_transport_replay.py'
    harness = load_module('unchanged_assembly_replay', replay_helper, REPLAY_SHA)
    lock = (OUT / 'assembly.lock').open('w')
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    runner_sha = digest(Path(__file__))

    def guards():
        need(digest(Path(__file__)) == runner_sha and digest(plan_path) == args.plan_sha256 and
             digest(package / 'pilot_support.py') == SUPPORT_SHA and
             digest(compile_helper) == COMPILE_SHA and digest(replay_helper) == REPLAY_SHA,
             'Frozen execution source changed')
        for row in plan['files']:
            support.bound(package, row)
        need(digest(harness.C) == plan['checker_sha256'] and
             digest(harness.T / 'bin/lean') == plan['compiler_sha256'], 'Exact runtime changed')
        support.check_old_imports(plan)
        need(source_closure() == plan['all_source_pins'], 'Complete assembly source closure differs')

    for row in plan['modules']:
        support.copy_exact(support.bound(package, row['source']), support.module_path(row['module'], '.lean'))
    guards()
    receipt_path = OUT / 'receipt.json'
    if args.first == 0:
        need(not receipt_path.exists(), 'Do not repeat a previously started assembly')
        record = {'schema': 'p196-first19463-hosted-assembly-v1', 'status': 'PREFLIGHT',
                  'plan_sha256': args.plan_sha256, 'runner_sha256': runner_sha,
                  'review_sha256': digest(args.review), 'dispatch_sha256': digest(args.dispatch),
                  'github_run_id': os.environ.get('GITHUB_RUN_ID'), 'github_run_attempt': 1,
                  'source_commit': os.environ.get('GITHUB_SHA'), 'parent_commit': parent,
                  'accepted_imports': plan['accepted_imports'], 'completed_modules': [],
                  'old_import_builds': 0, 'old_proof_replays': 0, 'new_formula_checks': 0,
                  'solver_calls': 0, 'full_saved_refutation': 'UNPROVED', 'started_unix': time.time()}
    else:
        record = support.read_json(receipt_path)
        need(record['status'] == 'PASS_ASSEMBLY_PHASE' and record['next_index'] == args.first and
             record['plan_sha256'] == args.plan_sha256 and record['runner_sha256'] == runner_sha and
             record['review_sha256'] == digest(args.review) and
             record['dispatch_sha256'] == digest(args.dispatch) and
             record['source_commit'] == os.environ.get('GITHUB_SHA') and
             record['github_run_id'] == os.environ.get('GITHUB_RUN_ID'), 'Prior completed phase differs')
    need([r['module'] for r in record['completed_modules']] == MODULES[:args.first],
         'The accepted phase cursor differs')

    def check_completed(row, done):
        compiled_path = Path(done['compile_receipt'])
        official_path = Path(done['official_receipt'])
        compiled, official = map(support.read_json, [compiled_path, official_path])
        need(digest(compiled_path) == done['compile_receipt_sha256'] and
             digest(official_path) == done['official_receipt_sha256'] and
             compiled['status'] == 'COMPILER_SUCCESS' and compiled['returncode'] == 0 and
             compiled['module'] == row['module'] and compiled['harness_sha256'] == COMPILE_SHA and
             compiled['virtual_memory_limit_bytes'] == 8 * 1024**3 and compiled['timeout_seconds'] == 1200 and
             compiled['source_sha256'] == row['source']['sha256'] == done['source_sha256'] and
             compiled['object_sha256'] == done['object_sha256'] ==
             digest(support.module_path(row['module'], '.olean')) and
             digest(compiled_path.parent / 'source.lean.snapshot') == done['source_sha256'] and
             digest(compiled_path.parent / 'module.olean') == done['object_sha256'] and
             digest(compiled_path.parent / 'compiler.log') == compiled['compiler_log_sha256'],
             'Previously completed new compilation differs')
        need(official['status'] == 'PASS' and official['module'] == row['module'] and
             official['before'] == official['after'] == harness.closure(row['module']) and
             official['endpoints'] == row['endpoints'] and official['source_recompile'] is False and
             official['timeout_per_step'] == 1200 and official['address_space_limit_bytes'] == 8 * 1024**3 and
             official['checker_sha256'] == plan['checker_sha256'] and
             official['compiler_sha256'] == plan['compiler_sha256'], 'Prior official acceptance differs')
        support.check_completed_steps(official_path, official)

    for row, done in zip(plan['modules'], record['completed_modules']):
        check_completed(row, done)
    for row in plan['modules'][args.first:]:
        short = row['module'].removeprefix(PREFIX)
        need(not support.module_path(row['module'], '.olean').exists() and
             not (DELTA / row['compile_group']).exists() and
             not (Path('/dev/shm/p196_41ada_rup_new_module_attempts') / row['compile_group']).exists() and
             not (DELTA / 'transport_kernel_verification' / short).exists(),
             'Preserve an existing incomplete target; do not repeat a gate')
    phase_path = OUT / f'phase_{args.first:03d}_{args.last:03d}.json'
    need(not phase_path.exists(), 'This phase was already attempted')
    record.update(status='RUNNING_FIRST_ASSEMBLY_GATES', phase=[args.first, args.last])
    support.write_json(receipt_path, record)
    support.write_json(phase_path, record)
    try:
        for index in range(args.first, args.last + 1):
            row = plan['modules'][index]
            module, group = row['module'], row['compile_group']
            short = module.removeprefix(PREFIX)
            guards()
            need(os.statvfs(ROOT).f_bavail * os.statvfs(ROOT).f_frsize >= 32 * 1024**2,
                 'The existing 32 MiB workspace reserve is required')
            parent_pid = os.getpid()

            def parent_death():
                if ctypes.CDLL(None).prctl(1, signal.SIGKILL, 0, 0, 0) != 0 or os.getppid() != parent_pid:
                    os._exit(125)

            with (OUT / (short.replace('.', '_') + '.compile_driver.log')).open('xb') as log:
                subprocess.run([sys.executable, '-E', str(compile_helper), module, '--group', group,
                                '--seconds', '1200', '--stack-kib', '262144'], check=True, timeout=1260,
                               stdout=log, stderr=subprocess.STDOUT, preexec_fn=parent_death)
            compiled_path = DELTA / group / 'attempt_0001/receipt.json'
            compiled = support.read_json(compiled_path)
            need(compiled['status'] == 'COMPILER_SUCCESS' and compiled['returncode'] == 0 and
                 compiled['module'] == module and compiled['source_sha256'] == row['source']['sha256'] and
                 compiled['harness_sha256'] == COMPILE_SHA and
                 compiled['virtual_memory_limit_bytes'] == 8 * 1024**3 and compiled['timeout_seconds'] == 1200,
                 'The first assembly compilation did not pass')
            need(digest(compiled_path.parent / 'source.lean.snapshot') == row['source']['sha256'] and
                 digest(compiled_path.parent / 'compiler.log') == compiled['compiler_log_sha256'] and
                 digest(compiled_path.parent / 'module.olean') == compiled['object_sha256'] ==
                 digest(support.module_path(module, '.olean')), 'Compiled object or retained log differs')
            current = {'module': module, 'source_sha256': row['source']['sha256'],
                       'object_sha256': compiled['object_sha256'], 'compile_receipt': str(compiled_path),
                       'compile_receipt_sha256': digest(compiled_path), 'status': 'COMPILED_PENDING_REPLAY'}
            record['current_module'] = current
            support.write_json(receipt_path, record)
            guards()
            namespace = row['endpoints'][0].rsplit('.', 1)[0]
            need(namespace.startswith(DECL) and all(e.rsplit('.', 1)[0] == namespace for e in row['endpoints']),
                 'Endpoint namespace differs')
            harness.TARGETS[short] = (namespace.removeprefix(DECL),
                                     [e.rsplit('.', 1)[1] for e in row['endpoints']],
                                     row['source']['sha256'], compiled['object_sha256'])
            old_argv = sys.argv
            try:
                sys.argv = [str(replay_helper), short]
                with (OUT / (short.replace('.', '_') + '.official_driver.log')).open('x') as log:
                    with contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
                        harness.main()
            finally:
                sys.argv = old_argv
            official_path = DELTA / 'transport_kernel_verification' / short / 'attempt_0001/receipt.json'
            official = support.read_json(official_path)
            need(official['status'] == 'PASS' and official['module'] == module and
                 official['endpoints'] == row['endpoints'] and official['source_recompile'] is False and
                 official['before'] == official['after'] == harness.closure(module) and
                 official['timeout_per_step'] == 1200 and official['address_space_limit_bytes'] == 8 * 1024**3,
                 'The first official replay or endpoint audit did not pass')
            support.check_completed_steps(official_path, official)
            guards()
            current.update(status='COMPILE_OFFICIAL_REPLAY_AXIOM_PASS', endpoints=row['endpoints'],
                           official_receipt=str(official_path), official_receipt_sha256=digest(official_path))
            record['completed_modules'].append(current)
            record.pop('current_module')
            support.write_json(receipt_path, record)
            print(json.dumps({'index': index, 'module': module, 'status': current['status']}), flush=True)
        for row, done in zip(plan['modules'], record['completed_modules']):
            check_completed(row, done)
        guards()
        record.update(status=('PASS_FIFTEEN_NEW_MODULES_64_ENDPOINTS_1683_BINDING_ASSEMBLY'
                              if args.last == 14 else 'PASS_ASSEMBLY_PHASE'),
                      next_index=args.last + 1, phase_finished_unix=time.time())
        support.write_json(receipt_path, record)
        support.write_json(phase_path, record)
    except BaseException as error:
        record.update(status='INCOMPLETE_OR_FAILED_PRESERVE_ALL_ATTEMPTS',
                      error_class=type(error).__name__, error=str(error), phase_finished_unix=time.time())
        support.write_json(receipt_path, record)
        support.write_json(phase_path, record)
        raise


if __name__ == '__main__':
    main()
