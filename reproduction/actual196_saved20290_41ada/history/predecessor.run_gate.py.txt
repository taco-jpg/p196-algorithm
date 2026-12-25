#!/usr/bin/env python3
"""First verification of original saved20283_20288 using the accepted20282 literal theorem."""
import argparse
import contextlib
import ctypes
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
SYSROOT = '/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain'
PLAN_SHA = 'bab59e65046c478e1f47e8d3364de2816fdb57f38be6e9d244c4873dd062d4ac'
BOOTSTRAP_COMMIT = 'bd813a009ba48b43310a428e26507a07291ec9c7'
MODULE_PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
DECL_PREFIX = 'Agent104.DFASafety.Native22Refutation.'
MODULES = [MODULE_PREFIX + 'SavedRup20283Literal', MODULE_PREFIX + 'SavedRup20283_20288Original']
BRANCH = 'research/41ada-saved20283-20288'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.tmp')
    with temporary.open('x') as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write('\n')
        handle.flush()
        os.fsync(handle.fileno())
    temporary.replace(path)


def bound(root, row):
    relative = Path(row['path'])
    need(not relative.is_absolute() and '..' not in relative.parts, 'Relative payload path required')
    path = root / relative
    need(path.is_file() and not path.is_symlink() and path.stat().st_size == row['bytes'] and
         digest(path) == row['sha256'], 'Exact payload differs: ' + str(relative))
    return path


def copy_exact(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    raw = source.read_bytes()
    if target.exists():
        need(target.is_file() and not target.is_symlink() and target.read_bytes() == raw,
             'Existing source or accepted object differs: ' + str(target))
    else:
        with target.open('xb') as handle:
            handle.write(raw)
            handle.flush()
            os.fsync(handle.fileno())


def module_path(module, suffix):
    return BASE.joinpath(*module.split('.')).with_suffix(suffix)


def check_old_imports(plan):
    for module, pins in plan['accepted_imports'].items():
        need(digest(module_path(module, '.lean')) == pins['source'] and
             digest(module_path(module, '.olean')) == pins['object'],
             'An accepted import differs: ' + module)


def check_source_closure(plan):
    found, pending = {}, list(MODULES)
    while pending:
        module = pending.pop()
        if module in found:
            continue
        source = module_path(module, '.lean')
        found[module] = digest(source)
        for line in source.read_text().splitlines():
            if line.startswith('import '):
                pending.extend(name for name in line[7:].split() if name.startswith('P196.'))
    need(found == plan['all_source_pins'], 'Exact thirty-nine-source union differs')


def check_completed_steps(receipt_path, receipt):
    need([step['stage'] for step in receipt['steps']] ==
         ['official_kernel_replay', 'imported_axiom_audit'], 'Official stages differ')
    for step in receipt['steps']:
        need(step['returncode'] == 0 and
             digest(receipt_path.parent / (step['stage'] + '.log')) == step['log_sha256'],
             'Official stage or retained log differs')


def main():
    need(__debug__, 'Optimized Python is unsupported')
    parser = argparse.ArgumentParser()
    parser.add_argument('--review', type=Path, required=True)
    parser.add_argument('--dispatch', type=Path, required=True)
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    need(os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and
         os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm' and
         os.environ.get('GITHUB_REF_NAME') == BRANCH,
         'The reviewed first hosted pilot is required')
    need(os.environ.get('LEAN_SYSROOT') == SYSROOT, 'Explicit original LEAN_SYSROOT required')
    need(digest(package / 'gate_plan.json') == PLAN_SHA, 'Pilot plan differs')
    plan = read_json(package / 'gate_plan.json')
    need([row['module'] for row in plan['modules']] == MODULES and plan['endpoints'] == 31 and
         len(plan['accepted_imports']) == 47 and len(plan['all_source_pins']) == 39 and
         plan['bootstrap_commit'] == BOOTSTRAP_COMMIT,
         'Two-module proof scope differs')
    review, dispatch = read_json(args.review), read_json(args.dispatch)
    need(review['status'] == 'PASS_SAVED20283_20288_TWO_MODULE_HOSTED_PACKET' and
         review['plan_sha256'] == PLAN_SHA and review['runner_sha256'] == digest(Path(__file__)) and
         review['bootstrap_commit'] == BOOTSTRAP_COMMIT and review['modules'] == MODULES and
         review['endpoints'] == 31 and review['old_proof_replays'] == 0,
         'An exact independent first-pilot review is required')
    parent = subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD'], text=True).strip()
    need(len(parent.split()) == 1 and parent == BOOTSTRAP_COMMIT and dispatch['parent_commit'] == parent and
         dispatch['branch'] == BRANCH and dispatch['review_sha256'] == digest(args.review) and
         dispatch['runner_sha256'] == digest(Path(__file__)) and dispatch['plan_sha256'] == PLAN_SHA and
         dispatch['attempt'] == 1, 'Single-parent dispatch binding differs')
    for row in plan['files']:
        bound(package, row)
    bootstrap = DELTA / 'pattern24507_hosted_bootstrap'
    restored = read_json(bootstrap / 'bootstrap_receipt.json')
    need(restored['status'] == 'READY_EXACT_TOOLS_AND_40_IMPORTS_NOT_A_PROOF' and
         restored['plan_sha256'] == plan['bootstrap_plan_sha256'] and
         restored['target_acceptance'] == 'PENDING' and restored['old_official_replays'] == 0,
         'The unchanged restoration-only bootstrap must finish first')
    compile_helper = DELTA / 'run_local_new_module.py'
    original_replay_helper = DELTA / 'run_first_transport_replay.py'
    need(digest(original_replay_helper) == plan['original_replay_helper_sha256'],
         'Original accepted replay helper differs')
    replay_helper = DELTA / 'run_saved20283_20288_first_replay.py'
    copy_exact(package / 'helpers/run_saved_batch_first_replay.py', replay_helper)
    copy_exact(package / 'helpers/run_local_new_module.py', compile_helper)
    need(digest(compile_helper) == plan['compile_helper_sha256'] and
         digest(replay_helper) == plan['replay_helper_sha256'], 'Original proof helper differs')
    spec = importlib.util.spec_from_file_location('saved20283_20288_original_replay_helper', replay_helper)
    harness = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(harness)
    need(digest(harness.C) == plan['checker_sha256'] and
         digest(harness.T / 'bin/lean') == plan['compiler_sha256'], 'Exact tool identity differs')
    evidence = DELTA / 'saved20283_20288_hosted_gate_result'
    evidence.mkdir(parents=True, exist_ok=False)
    record = {'schema': 'p196-saved20283_20288-hosted-first-gate-result-v1', 'status': 'PREFLIGHT',
              'plan_sha256': PLAN_SHA, 'runner_sha256': digest(Path(__file__)),
              'review_sha256': digest(args.review), 'dispatch_sha256': digest(args.dispatch),
              'github_run_id': os.environ.get('GITHUB_RUN_ID'), 'github_run_attempt': 1,
              'source_commit': os.environ.get('GITHUB_SHA'), 'parent_commit': parent,
              'old_proof_replays': 0, 'old_import_builds': 0, 'solver_calls': 0,
              'shape_census_runs': 0, 'environment_part022_executed': False,
              'full_saved_refutation': 'UNPROVED', 'completed_modules': [],
              'started_utc_unix': time.time()}
    receipt = evidence / 'receipt.json'
    write_json(receipt, record)
    try:
        donor_path = package / 'restore_donor.py'
        donor_spec = importlib.util.spec_from_file_location('saved20283_20288_accepted_donor_restore', donor_path)
        donor = importlib.util.module_from_spec(donor_spec)
        donor_spec.loader.exec_module(donor)
        record['donor_restoration'] = donor.restore(package, plan, BASE)
        pattern_spec = importlib.util.spec_from_file_location(
            'saved20283_20288_accepted_pattern_restore', package / 'restore_accepted_pattern.py')
        pattern = importlib.util.module_from_spec(pattern_spec)
        pattern_spec.loader.exec_module(pattern)
        record['pattern_restoration'] = pattern.restore(package, plan, BASE)
        literal_spec = importlib.util.spec_from_file_location(
            'saved20283_20288_accepted_literal_restore', package / 'restore_accepted_literal.py')
        literal = importlib.util.module_from_spec(literal_spec)
        literal_spec.loader.exec_module(literal)
        record['literal_restoration'] = literal.restore(package, plan, BASE)
        successor_spec = importlib.util.spec_from_file_location(
            'saved20283_20288_accepted_successor_restore', package / 'restore_accepted_successor_literal.py')
        successor = importlib.util.module_from_spec(successor_spec)
        successor_spec.loader.exec_module(successor)
        record['successor_literal_restoration'] = successor.restore(package, plan, BASE)
        protected = read_json(package / 'original_bootstrap_plan.json')
        need(harness.closure(protected['target']) == protected['exact_closure'],
             'Unrelated historical target or its imports changed')
        record['protected_historical_target'] = protected['target']
        record['new_RUP_checks'] = 0
        record['new_application_specific_literal_proofs'] = 0
        record['accepted_literal_reused'] = True
        record['new_application_specific_donor_transports'] = 1
        record['new_application_specific_unit_consequences'] = 1
        record['logical_imports'] = 37
        record['protected_accepted_inputs'] = 47
        write_json(receipt, record)
        for row in plan['modules']:
            short = row['module'].removeprefix(MODULE_PREFIX)
            need(not module_path(row['module'], '.olean').exists() and
                 not (DELTA / row['compile_group']).exists() and
                 not (Path('/dev/shm/p196_41ada_rup_new_module_attempts') / row['compile_group']).exists() and
                 not (DELTA / 'transport_kernel_verification' / short).exists(),
                 'Preserve an existing target attempt; do not repeat the pilot')
            copy_exact(bound(package, row['source']), module_path(row['module'], '.lean'))
        check_old_imports(plan)
        check_source_closure(plan)
        record['status'] = 'RUNNING_FIRST_NEW_GATES'
        write_json(receipt, record)
        for row in plan['modules']:
            module, group = row['module'], row['compile_group']
            short = module.removeprefix(MODULE_PREFIX)
            driver_log = evidence / (short.replace('.', '_') + '.compile_driver.log')
            parent_pid = os.getpid()
            def parent_death():
                if ctypes.CDLL(None).prctl(1, signal.SIGKILL, 0, 0, 0) != 0 or os.getppid() != parent_pid:
                    os._exit(125)
            with driver_log.open('xb') as log:
                subprocess.run([sys.executable, '-E', str(compile_helper), module,
                                '--group', group, '--seconds', '1200', '--stack-kib', '262144'],
                               check=True, timeout=1260, stdout=log, stderr=subprocess.STDOUT,
                               preexec_fn=parent_death)
            compiled_path = DELTA / group / 'attempt_0001/receipt.json'
            compiled = read_json(compiled_path)
            need(compiled['status'] == 'COMPILER_SUCCESS' and compiled['returncode'] == 0 and
                 compiled['module'] == module and compiled['source_sha256'] == row['source']['sha256'] and
                 compiled['harness_sha256'] == plan['compile_helper_sha256'] and
                 compiled['virtual_memory_limit_bytes'] == 8 * 1024**3 and compiled['timeout_seconds'] == 1200,
                 'The first new compilation did not pass')
            need(digest(compiled_path.parent / 'source.lean.snapshot') == row['source']['sha256'] and
                 digest(compiled_path.parent / 'compiler.log') == compiled['compiler_log_sha256'] and
                 digest(compiled_path.parent / 'module.olean') == compiled['object_sha256'] ==
                 digest(module_path(module, '.olean')), 'New compiled object or log differs')
            current = {'module': module, 'source_sha256': row['source']['sha256'],
                       'object_sha256': compiled['object_sha256'],
                       'compile_receipt': str(compiled_path), 'compile_receipt_sha256': digest(compiled_path),
                       'status': 'COMPILED_PENDING_FIRST_OFFICIAL_REPLAY'}
            record['current_module'] = current
            write_json(receipt, record)
            expected_endpoints = ([DECL_PREFIX + 'SavedRup20283Literal.literal_unsat']
                if short == 'SavedRup20283Literal' else
                [DECL_PREFIX + 'SavedRup' + str(i) + 'Original.' + e
                 for i in row['saved_ids'] for e in ['formula_exact', 'local_unsat',
                 'hint_indices_exact', 'hint_indices_initial', 'compactCore_entails']])
            need(row['endpoints'] == expected_endpoints, 'Exact per-action endpoint namespaces differ')
            harness.TARGETS[short] = ('', row['endpoints'],
                                     row['source']['sha256'], compiled['object_sha256'])
            previous_argv = sys.argv
            try:
                sys.argv = [str(replay_helper), short]
                with (evidence / (short.replace('.', '_') + '.official_driver.log')).open('x') as log:
                    with contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
                        harness.main()
            finally:
                sys.argv = previous_argv
            official_path = DELTA / 'transport_kernel_verification' / short / 'attempt_0001/receipt.json'
            official = read_json(official_path)
            need(official['status'] == 'PASS' and official['module'] == module and
                 official['endpoints'] == row['endpoints'] and
                 official['before'] == official['after'] == harness.closure(module) and
                 official['source_recompile'] is False and official['timeout_per_step'] == 1200 and
                 official['address_space_limit_bytes'] == 8 * 1024**3,
                 'The first official replay and axiom audit did not pass')
            check_completed_steps(official_path, official)
            current.update(status='COMPILE_OFFICIAL_REPLAY_AXIOM_PASS',
                           official_receipt=str(official_path), official_receipt_sha256=digest(official_path),
                           endpoints=row['endpoints'], saved_ids=row['saved_ids'])
            record['completed_modules'].append(current)
            record.pop('current_module')
            write_json(receipt, record)
            print(json.dumps({'module': module, 'status': current['status']}), flush=True)
        check_old_imports(plan)
        check_source_closure(plan)
        need(harness.closure(protected['target']) == protected['exact_closure'],
             'Unrelated historical target changed during the new gates')
        record.update(status='PASS_TWO_NEW_MODULES_31_ENDPOINTS_SIX_ORIGINAL_BINDINGS',
                      modules=2, endpoints=31, saved_local_instances=6, owned_saved_ids=list(range(20283,20289)),
                      finished_utc_unix=time.time())
        write_json(receipt, record)
    except BaseException as error:
        record.update(status='INCOMPLETE_OR_FAILED_PRESERVE_ALL_ATTEMPTS',
                      error_class=type(error).__name__, error=str(error), finished_utc_unix=time.time())
        write_json(receipt, record)
        raise


if __name__ == '__main__':
    main()
