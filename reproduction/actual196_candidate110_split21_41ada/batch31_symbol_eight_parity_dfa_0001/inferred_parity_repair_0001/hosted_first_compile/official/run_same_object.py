#!/usr/bin/env python3
"""Check the just-produced immutable object once and audit six endpoints by a fresh import."""
import argparse, hashlib, importlib.util, json, os, pathlib, re, sys
ROOT = pathlib.Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'batch31_symbol_eight_parity_dfa_0001/inferred_parity_repair_0001/first_compile'
STATE = D / 'hosted_first_compile'
G = D / 'official_gate'
B = ROOT / 'anchored_successor_normalization/native/lean'
T = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux'
C = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
STAGE = pathlib.Path('/tmp/p196_batch31_symbol_eight_parity_dfa_0001_inferred_parity_repair1_first_compile_staging/Batch31SymbolEightParityDFA0001/attempt_0001')
MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParityDFA0001'
NAME = 'Batch31SymbolEightParityDFA0001'
NAMESPACE = 'Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParityDFA0001'
SOURCE_SHA = '5462ede18c30957088ae63486b332afc5db5e1377b6f732e14e21b7fba0f1418'
SOURCE_BYTES = 11946
HELPER_SHA = '5d8d0d10f671feda79226404db79669fc42a6767948278ee3926072d5acbb0c5'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
def need(value, message):
    if not value: raise RuntimeError(message)
def sha(p):
    with p.open('rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()
def write(p, value):
    p.parent.mkdir(parents=True, exist_ok=True)
    temp = p.with_name(p.name + '.tmp')
    with temp.open('w') as f:
        json.dump(value, f, indent=2); f.write('\n'); f.flush(); os.fsync(f.fileno())
    os.replace(temp, p)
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

def checked(path, pin, size=None):
    need(path.is_file() and not path.is_symlink(), 'Regular exact current input')
    need(size is None or path.stat().st_size == size, 'Exact current input length')
    need(sha(path) == pin, 'Exact current input digest')
    return path

def load(path, pin=None):
    if pin is not None:
        checked(path, pin)
    need(path.is_file() and not path.is_symlink(), 'Regular JSON evidence')
    return json.loads(path.read_bytes())

def protect(files):
    out = {}
    for row in files:
        path = pathlib.Path(row['path'])
        need(path.is_absolute() and '..' not in path.parts, 'Canonical absolute protection')
        checked(path, row['sha256'], row['bytes'])
        key = str(path)
        need(key not in out or out[key] == row['sha256'], 'Consistent explicit protected alias')
        out[key] = row['sha256']
    return out

def current_scope(package, plan, report, report_pin):
    target = B.joinpath(*MODULE.split('.')).with_suffix('.lean')
    inputs = load(D / 'harness/execution_inputs.json', plan['execution_inputs_sha256'])
    inventory = load(D / 'harness/import_inventory.json', plan['inventory_sha256'])
    endpoint = load(D / 'harness/endpoint_plan.json', plan['endpoint_plan_sha256'])
    need(endpoint['module'] == MODULE and endpoint['endpoint_count'] == 6 and
         [row['qualified_name'] for row in endpoint['endpoints']] == plan['endpoints'] and
         [row['name'] for row in endpoint['endpoints']] ==
         ["run_projection","acceptance_iff","four_aliases_separated","packed_step_correspondence","packed_run_correspondence","indexed_terminal_update"],
         'Exactly the accepted six endpoint statements')
    need(inventory['module'] == MODULE and inventory['accepted_dependency_modules'] == 16 and
         inventory['required_dependency_modules'] == 16 and inventory['pending_full_dependency_modules'] == [] and
         inventory['prospective_total_module_closure'] == 17 and len(inventory['modules']) == 16,
         'Exactly the accepted 16 imports and additive 17-module closure')
    imported = {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']}
                for row in inventory['modules']}
    need(len(imported) == 16 and MODULE not in imported, 'Unique imported modules')
    receipt_path = STAGE / 'receipt.json'
    cr = load(receipt_path, report['compile_receipt_sha256'])
    expected_command = [str(T / 'bin/lean'), '-j1', '-s262144', '-DwarningAsError=true',
                        '-o', str(STAGE / 'module.olean'), str(target)]
    need(cr['status'] == 'COMPILER_SUCCESS' and type(cr['returncode']) is int and cr['returncode'] == 0 and
         cr['module'] == MODULE and cr['source_sha256'] == SOURCE_SHA and
         cr['harness_sha256'] == plan['harness_sha256'] and
         cr['compiler_sha256'] == plan['runtime']['compiler_sha256'] and cr['command'] == expected_command and
         cr['timeout_seconds'] == 120 and cr['virtual_memory_limit_bytes'] == 8589934592 and
         cr['official_replay'] is False and cr['old_import_build'] is False and
         cr['protected_inputs_unchanged'] is True and
         cr['protected_inputs_before'] == cr['protected_inputs_after'],
         'Same genuine successful first strict compile, with unchanged resources')
    original = {row['path']: row['sha256'] for row in inputs['protected_files']}
    need(len(original) == len(inputs['protected_files']) == int('44'), 'Exact additive original inputs')
    original[str(target)] = SOURCE_SHA
    need(cr['protected_inputs_before'] == original and len(original) == int('45'),
         'All reviewed original inputs plus the untouched target source')
    checked(target, SOURCE_SHA, SOURCE_BYTES)
    checked(STAGE / 'source.lean.snapshot', SOURCE_SHA, SOURCE_BYTES)
    object_path = checked(target.with_suffix('.olean'), cr['object_sha256'], cr['object_bytes'])
    checked(STAGE / 'module.olean', cr['object_sha256'], cr['object_bytes'])
    need(type(cr['object_bytes']) is int and cr['object_bytes'] >= 64, 'Exact produced object size')
    with object_path.open('rb') as stream:
        need(stream.read(5) == b'olean', 'Produced object magic')
    need(report['status'] == 'COMPILED_ONLY_OFFICIAL_PENDING' and report['module'] == MODULE and
         report['source_sha256'] == SOURCE_SHA and report['object_sha256'] == cr['object_sha256'] and
         report['object_bytes'] == cr['object_bytes'] and report['compile_helper_invocations'] == 1 and
         report['new_target_compilations'] == 1 and report['official_replays'] == 0 and
         report['fresh_imported_axiom_audits'] == 0 and report['full_kernel_acceptance'] is False and
         report['old_import_compiles'] == report['old_proof_replays'] == 0,
         'The new compile report cannot imply previous official acceptance')
    closure = dict(imported)
    closure[MODULE] = {'source': SOURCE_SHA, 'object': cr['object_sha256']}
    need(len(closure) == 17 and report['complete_closure'] == closure,
         'The audited object is the sole current additive target')
    files = list(inputs['protected_files'])
    bound_paths = [
        target, target.with_suffix('.olean'), STAGE / 'receipt.json', STAGE / 'started.json',
        STAGE / 'source.lean.snapshot', STAGE / 'module.olean', STAGE / 'compiler.log', STAGE / 'mirrors.json',
        STATE / 'compiled_only_report.json', STATE / 'compile_invocation.json',
        D / 'first_compile_installation.json', D / 'harness/compile_new_module.py',
        D / 'harness/execution_inputs.json', D / 'harness/import_inventory.json',
        D / 'harness/endpoint_plan.json', D / 'first_compile_contract.json',
        D / 'hosted_runtime/NATIVE_RUNTIME_READY.json',
        package / 'plan.json', package / 'source_manifest.json', package / 'dispatch.json',
        package / 'independent_hosted_review.json', package / 'official/run_same_object.py',
        package / 'official/replay_owned_module.py']
    for path in bound_paths:
        need(path.is_file() and not path.is_symlink(), 'All original and current execution evidence must exist')
        files.append({'path': str(path), 'sha256': sha(path), 'bytes': path.stat().st_size})
    need(sha(STATE / 'compiled_only_report.json') == report_pin and
         sha(STAGE / 'compiler.log') == cr['compiler_log_sha256'],
         'Original receipt and caller-verified report remain bound')
    checked(T / 'bin/lean', plan['runtime']['compiler_sha256'])
    checked(C, plan['runtime']['checker_sha256'])
    return cr, closure, files

def save_completed_step_receipts(rec, helper_receipt, binding, before):
    locations = {}
    for ordinal, step in enumerate(rec['steps']):
        kind = step['stage']
        need(ordinal < 2 and kind == ['official_kernel_replay', 'imported_axiom_audit'][ordinal],
             'Only the two ordered original proof stages')
        need(step['timeout_seconds'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}[kind],
             'Exact original step-specific timeout')
        log = helper_receipt.parent / (kind + '.log')
        checked(log, step['log_sha256'])
        row = {'schema': 'p196-batch31-symbol-eight-parity-dfa-0001-inferred-parity-repair1-first-compile-separate-original-stage-receipt-v1',
               'stage': kind, 'ordinal': ordinal, 'module': MODULE,
               'source_sha256': SOURCE_SHA, 'object_sha256': binding['object_sha256'],
               'object_bytes': binding['object_bytes'],
               'original_compile_receipt_sha256': binding['compile_receipt_sha256'],
               'original_helper_receipt_sha256': sha(helper_receipt),
               'command': step['command'], 'returncode': step['returncode'], 'seconds': step['seconds'],
               'log_path': str(log), 'log_sha256': step['log_sha256'],
               'timeout_seconds': step['timeout_seconds'], 'address_space_limit_bytes': 8589934592,
               'source_recompile': False, 'accepted_import_compiles': 0,
               'accepted_import_replays': 0, 'accepted_by_independent_reviewer': False}
        path = G / (kind + '_receipt.json')
        need(not path.exists(), 'Never replace an original individual stage receipt')
        write(path, row)
        locations[kind] = {'path': str(path), 'sha256': sha(path), 'bytes': path.stat().st_size}
    return locations

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--package', type=pathlib.Path, required=True)
    ap.add_argument('--compile-report-sha256', required=True)
    args = ap.parse_args()
    package = args.package.resolve()
    plan_path = package / 'plan.json'
    plan = load(plan_path)
    plan_pin = sha(plan_path)
    need(package == pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve() / plan['package'] and
         os.environ.get('GITHUB_ACTIONS') == 'true' and
         os.environ.get('GITHUB_REPOSITORY') == 'taco-jpg/p196-algorithm' and
         os.environ.get('GITHUB_EVENT_NAME') == 'push' and os.environ.get('GITHUB_RUN_ATTEMPT') == '1',
         'Original reviewed hosted invocation only')
    dispatch = load(package / 'dispatch.json')
    review = load(package / 'independent_hosted_review.json', dispatch['independent_review_sha256'])
    need(review['status'] == plan['required_review_status'] ==
         'PASS_BATCH31_SYMBOL_EIGHT_PARITY_DFA_0001_INFERRED_PARITY_REPAIR1_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET' and
         review['reviewed_commit'] == dispatch['expected_parent'] and
         review['plan_sha256'] == dispatch['plan_sha256'] == plan_pin and
         review['official_wrapper_sha256'] == dispatch['official_wrapper_sha256'] ==
         plan['official_wrapper_sha256'] == sha(pathlib.Path(__file__)) and
         review['official_helper_sha256'] == dispatch['official_helper_sha256'] ==
         plan['official_helper_sha256'] == HELPER_SHA and
         review['module'] == MODULE and review['source_sha256'] == SOURCE_SHA and
         review['planned_new_target_compiles'] == 1 and review['planned_same_object_kernel_replays'] == 1 and
         review['planned_fresh_imported_axiom_audits'] == 1 and
         review['endpoint_count'] == 6 and review['endpoints'] == plan['endpoints'],
         'Independent source acceptance explicitly covers this new same-object boundary')
    need(plan['source_sha256'] == SOURCE_SHA and plan['source_bytes'] == SOURCE_BYTES and
         plan['module'] == MODULE and plan['accepted_dependencies'] == 16 and plan['target_closure'] == 17 and
         plan['planned_same_object_kernel_replays'] == plan['planned_fresh_imported_axiom_audits'] == 1 and
         plan['official_timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60},
         'Exact fixed official scope')
    report = load(STATE / 'compiled_only_report.json', args.compile_report_sha256)
    need(report['source_commit'] == os.environ['GITHUB_SHA'] and
         report['run_id'] == int(os.environ['GITHUB_RUN_ID']) and report['run_attempt'] == 1,
         'Actual compile report belongs to the same original invocation')
    cr, closure, files = current_scope(package, plan, report, args.compile_report_sha256)
    before = protect(files)
    need(len(before) == int('67') and plan['prospective_official_protection_entries'] == int('67'),
         'Exact reviewed prior and 23 current original/source verification protections')
    need(not G.exists() and not G.is_symlink(), 'No previous same-object attempt or partial recovery')
    G.mkdir()
    hp = checked(package / 'official/replay_owned_module.py', HELPER_SHA)
    binding = {'schema': 'p196-batch31-symbol-eight-parity-dfa-0001-inferred-parity-repair1-first-compile-actual-same-object-binding-v1',
               'status': 'Genuine first compile bound; first official stages not yet invoked',
               'module': MODULE, 'source_sha256': SOURCE_SHA, 'source_bytes': SOURCE_BYTES,
               'object_sha256': cr['object_sha256'], 'object_bytes': cr['object_bytes'],
               'compile_receipt_sha256': report['compile_receipt_sha256'],
               'compile_report_sha256': args.compile_report_sha256, 'hosted_plan_sha256': plan_pin,
               'independent_review_sha256': dispatch['independent_review_sha256'],
               'source_commit': report['source_commit'], 'run_id': report['run_id'], 'attempt': 1,
               'closure': closure, 'protected_before': before, 'endpoints': plan['endpoints'],
               'source_recompile': False, 'accepted_import_compiles': 0, 'accepted_import_replays': 0}
    write(G / 'actual_object_binding.json', binding)
    repair = pathlib.Path('/tmp/p196_41ada_runtime_io_repair')
    need(not repair.exists() or (repair.is_dir() and not any(repair.iterdir())),
         'No unpinned shared-library repair payload')
    os.environ['LEAN_SYSROOT'] = str(T)
    spec = importlib.util.spec_from_file_location('finite_label_first_official_helper', hp)
    need(spec is not None and spec.loader is not None, 'Pinned helper loader')
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    helper.R, helper.D, helper.B, helper.T, helper.C = ROOT, G, B, T, C
    helper.TIMEOUTS = {'official_kernel_replay': 120, 'imported_axiom_audit': 60}
    helper.NS = 'P196.FoldedDFAMonitor.NativeRefinements.'
    helper.TARGETS = {NAME: ('NativeRefinements.Batch31SymbolEightParityDFA0001',
                            ["run_projection","acceptance_iff","four_aliases_separated","packed_step_correspondence","packed_run_correspondence","indexed_terminal_update"],
                            SOURCE_SHA, cr['object_sha256'])}
    need(helper.closure(MODULE) == closure, 'Exact complete accepted same-object closure before kernel replay')
    invocation = {'schema': 'p196-batch31-symbol-eight-parity-dfa-0001-inferred-parity-repair1-first-compile-first-official-invocation-v1',
                  'status': 'RUNNING', 'binding_sha256': sha(G / 'actual_object_binding.json'),
                  'module': MODULE, 'source_sha256': SOURCE_SHA, 'object_sha256': cr['object_sha256'],
                  'object_bytes': cr['object_bytes'], 'hosted_plan_sha256': plan_pin,
                  'helper_sha256': HELPER_SHA, 'wrapper_sha256': sha(pathlib.Path(__file__)),
                  'expected_closure': closure, 'protected_before': before,
                  'source_recompile': False, 'accepted_import_compiles': 0, 'accepted_import_replays': 0,
                  'official_helper_invocations': 1}
    write(G / 'invocation.json', invocation)
    previous_argv = sys.argv
    try:
        sys.argv = [str(hp), NAME]
        helper.main()
        rp = G / 'transport_kernel_verification' / NAME / 'attempt_0001/receipt.json'
        rec = load(rp)
        separate = save_completed_step_receipts(rec, rp, binding, before)
        need(rec['status'] == 'PASS' and rec['module'] == MODULE and
             rec['before'] == rec['after'] == closure and rec['source_recompile'] is False and
             rec['address_space_limit_bytes'] == 8589934592 and rec['timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60} and
             rec['endpoints'] == plan['endpoints'],
             'Successful original same-object kernel replay and fresh imported audit')
        steps = rec['steps']
        expected = [
            ['official_kernel_replay', [str(C), '--verbose', MODULE]],
            ['imported_axiom_audit', [str(T / 'bin/lean'), '-j1', '-s262144',
                                     '-DwarningAsError=true', str(rp.parent / 'AxiomAudit.lean')]]]
        need(len(steps) == 2 and
             [[step['stage'], step['command']] for step in steps] == expected and
             all(type(step['returncode']) is int and step['returncode'] == 0 for step in steps),
             'Only the two exact new proof commands were invoked')
        need((rp.parent / 'official_kernel_replay.log').read_text().strip() == 'replaying ' + MODULE,
             'Exact sole kernel replay target')
        query = 'import ' + MODULE + '\n' + '\n'.join('#print axioms ' + ep for ep in plan['endpoints']) + '\n'
        need((rp.parent / 'AxiomAudit.lean').read_text() == query, 'Fresh query imports the unmodified compiled target')
        axioms = _audit((rp.parent / 'imported_axiom_audit.log').read_bytes(), plan['endpoints'])
        after = protect(files)
        need(after == before and helper.closure(MODULE) == closure, 'No protected source, object or evidence changed')
        invocation.update(status='PASS', protected_after=after, official_receipt_sha256=sha(rp),
                          ordered_axioms=axioms, separate_stage_receipts=separate,
                          official_replays=1, fresh_imported_axiom_audits=1, fresh_endpoint_audits=6)
        write(G / 'invocation.json', invocation)
        write(STATE / 'official_report.json', {
            'schema': 'p196-batch31-symbol-eight-parity-dfa-0001-inferred-parity-repair1-first-compile-first-compile-official-report-v1',
            'status': 'PASS_ACTUAL_FIRST_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AUDIT_REVIEW_PENDING',
            'module': MODULE, 'source_sha256': SOURCE_SHA, 'source_bytes': SOURCE_BYTES,
            'object_sha256': cr['object_sha256'], 'object_bytes': cr['object_bytes'],
            'source_commit': report['source_commit'], 'run_id': report['run_id'], 'run_attempt': 1,
            'compile_receipt_sha256': report['compile_receipt_sha256'],
            'compile_report_sha256': args.compile_report_sha256,
            'official_helper_receipt_sha256': sha(rp), 'official_invocation_sha256': sha(G / 'invocation.json'),
            'separate_stage_receipts': separate, 'endpoints': plan['endpoints'], 'ordered_axioms': axioms,
            'complete_closure': closure, 'protected_before': before, 'protected_after': after,
            'protected_inputs_unchanged': True, 'new_target_compilations': 1, 'official_replays': 1,
            'fresh_imported_axiom_audits': 1, 'fresh_endpoint_audits': 6,
            'source_recompile': False, 'accepted_import_compiles': 0, 'accepted_import_replays': 0,
            'independent_actual_acceptance_pending': True, 'root_full_acceptance': False,
            'P196': 'UNRESOLVED'})
    except BaseException as error:
        invocation.update(status='INCOMPLETE_OR_FAILED', error_class=type(error).__name__)
        try:
            invocation['protected_after'] = protect(files)
        except BaseException as protection_error:
            invocation['protection_error_class'] = type(protection_error).__name__
        write(G / 'invocation.json', invocation)
        raise
    finally:
        sys.argv = previous_argv

if __name__ == '__main__':
    main()
