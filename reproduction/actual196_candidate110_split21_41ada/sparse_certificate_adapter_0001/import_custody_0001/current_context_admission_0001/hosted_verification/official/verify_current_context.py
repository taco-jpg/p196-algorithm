#!/usr/bin/env python3
"""Verify one recovered target in a distinct restored context; never compile its sources."""
import argparse, contextlib, hashlib, importlib.util, json, os, pathlib, re, stat, sys
sys.dont_write_bytecode = True
ROOT = pathlib.Path("/tmp/p196_actual196_certificate_current_context_admission_0001")
OUT = pathlib.Path("/home/runner/work/_temp/actual196-certificate-current-context-admission-output")
B = pathlib.Path("/tmp/p196_actual196_certificate_current_context_admission_0001/project/lean")
T = pathlib.Path("/tmp/p196_actual196_certificate_current_context_admission_0001/toolchain/lean-4.19.0-linux")
C = pathlib.Path("/tmp/p196_actual196_certificate_current_context_admission_0001/toolchain/p196-checker-4265/bin/lean4checker")
MODULE = "P196.FoldedDFAMonitor.Actual196Certificate"
NAME = "Actual196Certificate"
HELPER_SHA = "334793c22df390958a77850fda4caf2578cca4f861256b9b3869d63cb19513d5"
REQUIREMENTS_SHA = "d9327c7d69a5645c191c8bc857b376094f1b025fbf997e112679cb9cc783552e"
INVENTORY_SHA = "2dc09372b5d46c4d8b90769e41c7f08c6e4c3fc8c8ba9b3851e0effdfb323074"
ENDPOINT_SHA = "53a1bcca816385926e7f4373e14db7bf3cf85e76ff6b99d15b7566c7ba2dfbe3"
KEY = "7b16903a823e0ffd58046190c46fe8642f920ef59fccc59334fc74b678adf450"
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def need(value, message):
    if not value:
        raise RuntimeError(message)

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def pin(path):
    return {'bytes': path.stat().st_size, 'sha256': sha(path)}

def write(path, value, exclusive=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    if exclusive:
        with path.open('x') as stream:
            json.dump(value, stream, indent=2); stream.write('\n')
            stream.flush(); os.fsync(stream.fileno())
    else:
        temp = path.with_name(path.name + '.tmp')
        with temp.open('w') as stream:
            json.dump(value, stream, indent=2); stream.write('\n')
            stream.flush(); os.fsync(stream.fileno())
        os.replace(temp, path)

def checked(path, expected, readonly=False):
    need(path.is_file() and not path.is_symlink(), 'Exact regular file')
    need(pin(path) == {'bytes': expected['bytes'], 'sha256': expected['sha256']}, 'Whole exact file identity')
    if readonly:
        need(path.stat().st_mode & 0o222 == 0, 'Restored input is read-only')
    return path

def read(path, expected_sha):
    need(path.is_file() and not path.is_symlink() and sha(path) == expected_sha, 'Frozen metadata body')
    return json.loads(path.read_bytes())

def _audit(raw, endpoints):
    observed = {}
    order = []
    text = raw.decode("utf-8")
    position = 0
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, "Unexpected fresh axiom-audit output")
        name, values = match.groups()
        need(name not in observed, "Duplicate axiom-audit endpoint")
        axioms = [] if values is None else [v.strip() for v in values.split(",") if v.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
             "Unapproved or duplicate axiom")
        observed[name] = axioms
        order.append(name)
        position = match.end()
    need(order == endpoints, "Fresh axiom audit does not cover the exact ordered endpoints")
    return observed


def protected(requirements):
    rows = requirements['destinations']
    result = {}
    for row in rows:
        path = pathlib.Path(row['path'])
        need(path.is_absolute() and path.is_relative_to(ROOT) and '..' not in path.parts, 'Owned input path')
        checked(path, row, readonly=True)
        need(str(path) not in result, 'Unique input path')
        result[str(path)] = {'bytes': row['bytes'], 'sha256': row['sha256']}
    need(len(result) == 48, 'Exactly48 restored protected paths')
    expected = {str(pathlib.Path(row['path']).relative_to(B))
                for row in rows if pathlib.Path(row['path']).is_relative_to(B)}
    observed = set()
    for path in B.rglob('*'):
        need(not path.is_symlink(), 'No project resolver symlinks')
        if path.is_file():
            observed.add(str(path.relative_to(B)))
        else:
            need(path.is_dir(), 'No special project entries')
        need(path.stat().st_mode & 0o222 == 0, 'Project input tree is read-only')
    need(observed == expected and len(observed) == 46, 'Exact project resolver inventory with no extra imports or sidecars')
    return result

def package_protections(package, plan):
    manifest_path = OUT / 'coordinator_runtime_controls.json'
    need(manifest_path.is_file() and not manifest_path.is_symlink() and
         manifest_path.stat().st_mode & 0o222 == 0, 'Frozen current runtime control manifest')
    runtime = json.loads(manifest_path.read_bytes())
    need(runtime['schema'] == 'p196.actual196_certificate.current_context_admission.runtime_controls.v1',
         'Exact runtime control schema')
    rows = dict(plan['frozen_controls'])
    for relative, expected in runtime['controls'].items():
        need(relative not in rows or rows[relative] == expected, 'Consistent frozen control aliases')
        rows[relative] = expected
    result = {}
    for relative, expected in rows.items():
        path = package / relative
        need(path.resolve().is_relative_to(package.resolve()) and '..' not in pathlib.PurePosixPath(relative).parts,
             'Frozen control stays in package')
        checked(path, expected, readonly=True)
        result[relative] = pin(path)
    for relative in ('coordinator_runtime_controls.json', 'actual_context.json', 'operation_claim.json'):
        path = OUT / relative
        need(path.is_file() and not path.is_symlink() and path.stat().st_mode & 0o222 == 0,
             'Read-only exact current invocation binding')
        result['@runtime/' + relative] = pin(path)
    return result

def main():
    need(__debug__ and sys.flags.optimize == 0, 'Assertions enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=pathlib.Path, required=True)
    parser.add_argument('--plan-sha256', required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    plan = read(package / 'plan.json', args.plan_sha256)
    need(plan['schema'] == 'p196.actual196_certificate.current_context_admission.plan.v1' and
         plan['module'] == MODULE and plan['source_compilations'] == 0 and
         plan['accepted_dependency_kernel_replays'] == 0 and
         plan['target_kernel_limit'] == plan['fresh_axiom_audit_limit'] == 1,
         'Distinct current-context verification scope')
    actual = json.loads((OUT / 'actual_context.json').read_bytes())
    claim = json.loads((OUT / 'operation_claim.json').read_bytes())
    need(claim['status'] == 'ENTERED_ONCE_NO_RETRY' and claim['actual'] == actual and
         claim['plan_sha256'] == args.plan_sha256 and claim['source_compilations'] == 0,
         'Consumed current authorization before subject entry')
    requirements = read(package / 'requirements.json', REQUIREMENTS_SHA)
    inventory = read(package / 'import_inventory.json', INVENTORY_SHA)
    endpoints = read(package / 'endpoint_plan.json', ENDPOINT_SHA)
    need(inventory['accepted_dependency_modules'] == 21 and
         inventory['pending_full_dependency_modules'] == [] and
         inventory['restored_context_modules'] == 22 and
         inventory['target_reachable_dependencies'] == 20 and inventory['target_reachable_closure'] == 21 and
         len(inventory['modules']) == 21 and inventory['current_context_accepted'] is False,
         'Exact accepted21 and new target context boundary')
    names = [row['qualified_name'] for row in endpoints['endpoints']]
    need(endpoints['endpoint_count'] == len(names) == 4 and names == plan['endpoints'],
         'Four exact ordered current endpoint names')
    expected_closure = {row['module']: {'source': row['source']['sha256'], 'object': row['object']['sha256']}
                        for row in inventory['modules'] if row['target_reachable']}
    target = inventory['target']
    expected_closure[MODULE] = {'source': target['source']['sha256'], 'object': target['object']['sha256']}
    need(len(expected_closure) == 21 and MODULE not in {row['module'] for row in inventory['modules']},
         'Target reachable closure21 with distinct extra accepted dependency')
    before = protected(requirements)
    controls_before = package_protections(package, plan)
    target_source = checked(pathlib.Path(target['source_path']), target['source'], readonly=True)
    target_object = checked(pathlib.Path(target['object_path']), target['object'], readonly=True)
    target_trace = checked(pathlib.Path(target['trace_path']), target['trace'], readonly=True)
    toolchain = B / 'lean-toolchain'
    key = hashlib.sha256(toolchain.read_bytes().strip() + target_object.read_bytes() + target_trace.read_bytes()).hexdigest()
    need(key == KEY == target['prior_accepted_key'], 'Historical target-byte key; not current context acceptance')
    write(OUT / 'protection_before.json', {'inputs': before, 'controls': controls_before}, exclusive=True)
    helper_path = package / 'official/replay_owned_module.py'
    need(sha(helper_path) == HELPER_SHA, 'Exact adapted helper')
    gate = OUT / 'official_gate'
    need(not gate.exists() and not gate.is_symlink(), 'No prior current-context helper attempt')
    gate.mkdir()
    repair = ROOT / 'loader_empty'
    need(repair.is_dir() and not repair.is_symlink() and not any(repair.iterdir()), 'Empty owned loader supplement')
    for key_name in list(os.environ):
        if key_name.startswith('LEAN_') or key_name in {
                'GH_TOKEN', 'GITHUB_TOKEN', 'LD_PRELOAD', 'LD_AUDIT', 'LD_LIBRARY_PATH',
                'PYTHONPATH', 'PYTHONHOME', 'PYTHONSTARTUP'}:
            os.environ.pop(key_name, None)
    os.environ['LEAN_SYSROOT'] = str(T)
    os.environ['PATH'] = str(T / 'bin') + ':/usr/bin:/bin'
    os.environ['HOME'] = str(ROOT / 'empty_home')
    os.environ['LANG'] = 'C.UTF-8'
    os.environ['LC_ALL'] = 'C.UTF-8'
    spec = importlib.util.spec_from_file_location('actual196_current_context_pinned_helper', helper_path)
    need(spec is not None and spec.loader is not None, 'Pinned helper loader')
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    helper.R, helper.D, helper.B, helper.T, helper.C = ROOT, gate, B, T, C
    helper.NS = 'P196.FoldedDFAMonitor.'
    helper.TIMEOUTS = {'official_kernel_replay': 120, 'imported_axiom_audit': 60}
    helper.TARGETS = {NAME: ('Agent104.DFASafety.',
                            [name.removeprefix('Agent104.DFASafety.') for name in names],
                            target['source']['sha256'], target['object']['sha256'])}
    stage_entries = []
    def stage_guard(kind):
        need(kind in ('official_kernel_replay', 'imported_axiom_audit'), 'Only two authorized stage kinds')
        need(kind not in stage_entries and
             (not stage_entries if kind == 'official_kernel_replay' else
              stage_entries == ['official_kernel_replay']), 'Ordered one-shot stage guard')
        need(protected(requirements) == before and package_protections(package, plan) == controls_before and
             helper.closure(MODULE) == expected_closure, 'Exact unchanged inputs before each stage')
        stage_entries.append(kind)
    helper.STAGE_GUARD = stage_guard
    need(helper.closure(MODULE) == expected_closure, 'Exact source-discovered target import closure')
    invocation = {'schema': 'p196.actual196_certificate.current_context_admission.official_invocation.v1',
        'status': 'ENTERED_ONCE_UNKNOWN_UNTIL_RECEIPTS', 'actual': actual,
        'scope_id': plan['scope_id'], 'plan_sha256': args.plan_sha256, 'module': MODULE,
        'historical_target_key': KEY, 'target': target, 'helper_sha256': HELPER_SHA,
        'source_compilations': 0, 'accepted_dependency_kernel_replays': 0,
        'target_checker_invocation_limit': 1, 'fresh_audit_lean_invocation_limit': 1,
        'audit_query_is_new_lean_text': True, 'target_source_compilation_forbidden': True,
        'current_context_accepted': False}
    write(OUT / 'official_invocation.json', invocation, exclusive=True)
    previous_argv = sys.argv
    report = {'schema': 'p196.actual196_certificate.current_context_admission.official_report.v1',
              'status': 'INCOMPLETE_CURRENT_CONTEXT_ADMISSION', 'actual': actual,
              'source_compilations': 0, 'accepted_dependency_kernel_replays': 0,
              'restored_dependency_count': 21, 'restored_context_modules': 22,
              'target_reachable_closure': 21, 'extra_dependency_fresh_replay_claimed': False,
              'historical_target_key': KEY, 'historical_context_admission_claimed': False,
              'Root_FULL_accepted': False, 'P196': 'UNRESOLVED'}
    receipt_path = gate / 'transport_kernel_verification' / NAME / 'attempt_0001/receipt.json'
    try:
        sys.argv = [str(helper_path), NAME]
        with (OUT / 'official_helper_stdout.log').open('x') as log, contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
            helper.main()
        need(receipt_path.is_file() and not receipt_path.is_symlink(), 'Saved current helper receipt')
        receipt = json.loads(receipt_path.read_bytes())
        steps = receipt.get('steps', [])
        expected_commands = [
            ['official_kernel_replay', [str(C), '--verbose', MODULE]],
            ['imported_axiom_audit', [str(T / 'bin/lean'), '-j1', '-s262144', '-DwarningAsError=true',
                                     str(receipt_path.parent / 'AxiomAudit.lean')]]]
        for i, step in enumerate(steps):
            need(i < 2 and [step['stage'], step['command']] == expected_commands[i],
                 'Exact authorized saved stage command')
            log_path = receipt_path.parent / (step['stage'] + '.log')
            need(log_path.is_file() and sha(log_path) == step['log_sha256'], 'Saved complete stage log identity')
            write(OUT / ('kernel_receipt.json' if i == 0 else 'axiom_receipt.json'), {
                'schema': 'p196.actual196_certificate.current_context_admission.stage_receipt.v1',
                'actual': actual, 'module': MODULE, 'stage': step, 'helper_receipt_sha256': sha(receipt_path),
                'object': target['object'], 'expected_closure': expected_closure,
                'source_compilations': 0, 'fresh_audit_query_processed': i == 1,
                'full_acceptance': False}, exclusive=True)
        need(receipt['status'] == 'PASS' and receipt['module'] == MODULE and
             receipt['before'] == receipt['after'] == expected_closure and
             receipt['source_recompile'] is False and receipt['address_space_limit_bytes'] == 8589934592 and
             receipt['timeout_by_stage'] == helper.TIMEOUTS and receipt['endpoints'] == names,
             'Current helper passed both authorized stages in exact context')
        need(len(steps) == 2 and all(type(step['returncode']) is int and step['returncode'] == 0 for step in steps) and
             stage_entries == ['official_kernel_replay', 'imported_axiom_audit'], 'Exactly two successful current stages')
        need((receipt_path.parent / 'official_kernel_replay.log').read_text().strip() == 'replaying ' + MODULE,
             'Exact sole fresh kernel target')
        need((receipt_path.parent / 'AxiomAudit.lean').read_text() == endpoints['exact_query'],
             'Exact newly generated imported four-endpoint query')
        axioms = _audit((receipt_path.parent / 'imported_axiom_audit.log').read_bytes(), names)
        after = protected(requirements)
        controls_after = package_protections(package, plan)
        need(after == before and controls_after == controls_before and helper.closure(MODULE) == expected_closure,
             'Every pinned input and resolver entry unchanged')
        write(OUT / 'protection_after.json', {'inputs': after, 'controls': controls_after}, exclusive=True)
        report.update(status='PASS_CURRENT_CONTEXT_STAGES_INDEPENDENT_REVIEW_PENDING',
                      target_checker_invocations=1, fresh_audit_lean_invocations=1,
                      audit_query_is_new_lean_text=True, actual_kernel_events=[MODULE], endpoint_audits=4,
                      ordered_axioms=axioms, helper_receipt_sha256=sha(receipt_path),
                      exact_target_object=target['object'], expected_closure=expected_closure,
                      protected_inputs_unchanged=True, current_context_acceptance_pending=True)
        write(OUT / 'official_report.json', report, exclusive=True)
    except BaseException as error:
        report.update(error_class=type(error).__name__, stage_guards_entered=stage_entries,
                      subject_spawn_count_unproven_if_helper_receipt_missing=True)
        if receipt_path.is_file() and not receipt_path.is_symlink():
            report['helper_receipt_sha256'] = sha(receipt_path)
            report['saved_helper_receipt'] = json.loads(receipt_path.read_bytes())
        try:
            after = protected(requirements)
            report['protected_inputs_unchanged'] = after == before
            write(OUT / 'protection_after.json', {'inputs': after, 'controls': package_protections(package, plan)}, exclusive=True)
        except BaseException as integrity_error:
            report['integrity_error_class'] = type(integrity_error).__name__
        write(OUT / 'official_report.json', report, exclusive=True)
        raise RuntimeError('Current-context admission incomplete; preserved receipts are authoritative') from None
    finally:
        sys.argv = previous_argv

if __name__ == '__main__':
    main()
