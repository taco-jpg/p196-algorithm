#!/usr/bin/env python3
"""Replay one newly compiled anchored-reachable module exactly once, then audit it."""
import argparse, hashlib, importlib.util, json, os, pathlib, re, sys
ROOT = pathlib.Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_checked_numeric_characterization/first_compile'
A = ROOT / 'anchored_successor_normalization'
G = D / 'official_gate'
B = A / 'native/lean'
T = A / 'toolchain/lean-4.19.0-linux'
C = A / 'toolchain/p196-checker-4265/bin/lean4checker'
PLAN_SHA = '0eab9aada3524d16b536145a8c39f0bef5e696b8bf9f191715283022ac0e881a'
SOURCE_PLAN_SHA = '9aae9342136baf81a88553492c42193a7aa6c5eedef5107930bd13c76a2c0e48'
INVENTORY_SHA = '4a7d4d5bbfe6e2f20af6a3249f9de200aa51dbaabe33d88285ba05669ee95347'
ACCEPTED_REPORT_SHA = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
COMPILE_HARNESS_SHA = 'd80f1594136ed7037aa501504e3cae242c8056b3be989655ea4ec631f0db0c12'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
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

def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == '2ba7a3e94d8b96fd10eff467b5b31d1e749ed55fbbadae26c307e8f2391d6504' and
         sha(guard_path) == '4c75778a2ff75f844241d827b14af4ad35bf364eda54d56c059cd1fad6da6171',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_stage1_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_ACTUAL_CERTIFICATE_STAGE0_FULL_BINDING' and
         accepted['accepted_dependency_modules'] == 87 and accepted['complete_target_closure'] == 88 and
         accepted['protected_paths'] == 2760 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==
         accepted['stage0_source_recompiles'] == accepted['stage0_official_replays'] ==
         accepted['original_intake_calls'] == 0,
         'Already accepted stage0 proof is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == '2451748224b9b8a17a21596d3fd3256a517bd2acbbb9654380ca75634d785809',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCheckedNumericCharacterization'
    need(plan['schema'] == 'p196-profile-checked-numeric-characterization-first-official-plan-v1' and
         plan['source_packet_commit'] == 'fd5d91d7bcbf5c71ca1b3ce8404abb2dacc17e0e' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_profile_checked_numeric_characterization_41ada/hosted_first_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == plan['endpoint_count'] == 1 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'ProfileCheckedNumericCharacterization' and row['module'] == endpoint['module'] == module and
         endpoint['module_count'] == endpoint['endpoint_count'] == 1 and len(endpoint['endpoints']) == 1 and
         row['namespace'] == endpoint['namespace'] == 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.CheckedCharacterization' and
         row['endpoints'] == [entry['name'] for entry in endpoint['endpoints']] ==
         ['direct_rows_exact_iff_checked_numeric_clauses'] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         [entry['qualified_name'] for entry in endpoint['endpoints']] and
         row['source_sha256'] == endpoint['source_sha256'] == 'd14839a1c529d46013be4b88906168817ccdeca73291a308c0f990feab91ced2' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == '4767f618250ec3a03c0869ed3c57f1f834467805f87ea08c4de92080c2c35c90' and row['object_bytes'] == 59320 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and single endpoint')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 3644 and inventory['accepted_dependency_modules'] == 87 and
         inventory['prospective_total_module_closure'] == 88 and len(inventory['modules']) == 87 and
         inventory['direct_imports'] == inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactCertificateCompleteness'] and
         len(pins) == 87 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'ProfileCheckedNumericCharacterization': closure} and len(closure) == 88 and
         plan['accepted_import_module_count'] == 87 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == '0820ed94a2bb89307b8b0901bb8d5c05175db200916b148e65fe2c74a7db15fa' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 2760 and
         len(compiled['protected_inputs_before']) == 2761 and
         compiled['protected_inputs_before'] == compiled['protected_inputs_after'] and
         compiled['protected_inputs_unchanged'] is True,
         'All original compile protections remain exact')
    protected[str(ROOT / row['source'])] = row['source_sha256']
    need(protected == compiled['protected_inputs_before'], 'Exact original inputs plus sole target source')
    for name, pin in protected.items():
        path = pathlib.Path(name)
        need(path.is_absolute() and path.is_relative_to(ROOT) and '..' not in path.parts,
             'Original protection remains within the owned workspace')
        relative = str(path.relative_to(ROOT))
        need(relative in plan['files'] and plan['files'][relative]['sha256'] == pin,
             'Every original compile protection is retained in the official plan')
    existing = []
    for entry in inventory['modules']:
        need(pins[entry['module']] == {'source': entry['source_sha256'], 'object': entry['object_sha256']},
             'Every accepted import pair is unchanged')
        existing += [
            {'path': str(ROOT / entry['source']), 'sha256': entry['source_sha256'], 'bytes': entry['source_bytes']},
            {'path': str(ROOT / entry['object']), 'sha256': entry['object_sha256'], 'bytes': entry['object_bytes']}]
    need(len(existing) == 174, 'All accepted source and object files')
    return {'protected_existing_files': existing}

def protected(plan):
    out = {}
    for path, pin in plan['files'].items():
        p = ROOT / path
        need(p.is_file() and sha(p) == pin['sha256'] and p.stat().st_size == pin['bytes'], 'Evidence pin: ' + path)
        out[path] = pin['sha256']
    rest = json.loads((A / 'recovery/accepted_imports_restoration.json').read_bytes())
    need(rest['status'] == 'PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS' and rest['module_count'] == 42, 'Import restoration scope')
    need(rest['compile_calls'] == rest['kernel_replays'] == rest['ledger_writes'] == 0, 'Restoration must not infer new acceptance')
    for row in rest['protected_files']:
        p = pathlib.Path(row['path'])
        need(p.is_file() and sha(p) == row['sha256'] and p.stat().st_size == row['bytes'], 'Changed accepted import: ' + str(p))
        out[str(p.relative_to(ROOT))] = row['sha256']
    inventory = source_scope(plan)
    for pin in inventory['protected_existing_files']:
        p = ROOT / pin['path']
        need(p.is_file() and sha(p) == pin['sha256'] and p.stat().st_size == pin['bytes'], 'Changed protected existing input')
        out[pin['path']] = pin['sha256']
    for row in plan['modules']:
        sp, op = ROOT / row['source'], ROOT / row['object']
        need(sha(sp) == row['source_sha256'], 'Changed owned source')
        need(op.is_file() and not op.is_symlink() and sha(op) == row['object_sha256'], 'Changed or undiscoverable owned object')
        need(op.stat().st_size == row['object_bytes'] >= 64 and op.open('rb').read(5) == b'olean', 'Invalid owned object')
        cp, log, snap = ROOT / row['compile_receipt'], ROOT / row['compile_log'], ROOT / row['source_snapshot']
        need(sha(cp) == row['compile_receipt_sha256'] and sha(log) == row['compile_log_sha256'], 'Changed original compile evidence')
        cr = json.loads(cp.read_bytes())
        need(cr['status'] == 'COMPILER_SUCCESS' and cr['returncode'] == 0, 'No successful compile')
        need(cr['module'] == row['module'] and cr['source_sha256'] == row['source_sha256'] == sha(snap), 'Compile source binding')
        need(cr['object_sha256'] == row['object_sha256'] and cr['object_bytes'] == row['object_bytes'], 'Compile object binding')
        need(cr['harness_sha256'] == row['compile_harness_sha256'] and cr['compiler_sha256'] == plan['compiler_sha256'], 'Compile tool binding')
        need(cr['compiler_log_sha256'] == sha(log) and cr['protected_inputs_unchanged'] is True and cr['protected_inputs_before'] == cr['protected_inputs_after'], 'Compile protection evidence')
        need(cr['official_replay'] is False and cr['old_import_build'] is False and cr['virtual_memory_limit_bytes'] == 8 * 1024**3 and cr['timeout_seconds'] <= 1200, 'Compile scope/limits')
        for p in [sp, op, cp, log, snap]: out[str(p.relative_to(ROOT))] = sha(p)
    need(sha(T / 'bin/lean') == plan['compiler_sha256'] and sha(C) == plan['checker_sha256'], 'Runtime identity')
    out[str((T/'bin/lean').relative_to(ROOT))] = plan['compiler_sha256']
    out[str(C.relative_to(ROOT))] = plan['checker_sha256']
    return out

def main():
    need(re.fullmatch(r'[0-9a-f]{64}', PLAN_SHA) is not None, 'Actual successful ProfileCheckedNumericCharacterization compile receipt must be frozen first')
    ap = argparse.ArgumentParser(); ap.add_argument('name', choices=['ProfileCheckedNumericCharacterization']); args = ap.parse_args()
    pp = G / 'plan.json'; hp = G / 'replay_owned_module.py'
    need(sha(pp) == PLAN_SHA and sha(hp) == HELPER_SHA, 'Frozen plan/helper')
    plan = json.loads(pp.read_bytes())
    need(plan['module_count'] == 1 and plan['endpoint_count'] == 1 and len(plan['modules']) == 1, 'Owned scope')
    row = next(r for r in plan['modules'] if r['name'] == args.name)
    review = json.loads((G / 'independent_replay_review.json').read_bytes())
    need(review['status'] == 'PASS_PROFILE_CHECKED_NUMERIC_CHARACTERIZATION_FIRST_REPLAY_SOURCE_REVIEW' and review['plan_sha256'] == PLAN_SHA and review['wrapper_sha256'] == sha(pathlib.Path(__file__)) and review['helper_sha256'] == HELPER_SHA, 'Independent execution-boundary review')
    before = protected(plan)
    history = G / 'transport_kernel_verification' / args.name
    need(not list(history.glob('attempt_*')), 'Prior attempt exists; preserve its stages and review any recovery separately')
    repair = pathlib.Path('/tmp/p196_41ada_runtime_io_repair')
    need(not repair.exists() or (repair.is_dir() and not any(repair.iterdir())), 'Unpinned shared-library repair directory')
    os.environ['LEAN_SYSROOT'] = str(T)
    spec = importlib.util.spec_from_file_location('anchored_reachable_first_official_helper', hp)
    helper = importlib.util.module_from_spec(spec); spec.loader.exec_module(helper)
    helper.R, helper.D, helper.B, helper.T, helper.C = ROOT, G, B, T, C
    helper.NS = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.'
    helper.TARGETS = {args.name: ('AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.CheckedCharacterization', row['endpoints'], row['source_sha256'], row['object_sha256'])}
    expected_closure = helper.closure(row['module'])
    allowed = {r['module']: {'source':r['source_sha256'],'object':r['object_sha256']} for r in plan['modules']}
    allowed.update(plan['accepted_module_pins'])
    restoration = json.loads((A / 'recovery/accepted_imports_restoration.json').read_bytes())
    for pins in restoration['modules']:
        objects = [p for p in pins['files'] if p['path'].endswith('.olean')]
        need(len(objects) == 1, 'One exact object per accepted import')
        allowed[pins['module']] = {'source':pins['source_sha256'],'object':objects[0]['sha256']}
    need(all(allowed.get(m) == pins for m,pins in expected_closure.items()), 'Exact transitive source/object closure')
    need(expected_closure == plan['closures'][args.name], 'Frozen complete target closure')
    invocation = G / 'invocations' / (args.name + '.json')
    need(not invocation.exists(), 'Prior wrapper invocation exists')
    base = {'schema':'p196-profile-checked-numeric-characterization-first-replay-invocation-v1','status':'RUNNING','module':row['module'],'plan_sha256':PLAN_SHA,'wrapper_sha256':sha(pathlib.Path(__file__)),'helper_sha256':HELPER_SHA,'LEAN_SYSROOT':str(T),'expected_closure':expected_closure,'protected_before':before,'source_recompile':False,'accepted_import_replays':0}
    write(invocation, base)
    sys.argv = [str(hp), args.name]
    try:
        helper.main()
        rp = history / 'attempt_0001/receipt.json'; rec = json.loads(rp.read_bytes())
        eps = [row['namespace'] + '.' + e for e in row['endpoints']]
        need(rec['status'] == 'PASS' and rec['module'] == row['module'] and rec['before'] == rec['after'] == expected_closure, 'Complete same-object replay')
        need(rec['endpoints'] == eps and rec['source_recompile'] is False and rec['address_space_limit_bytes'] == 8*1024**3 and rec['timeout_per_step'] == 1200, 'Official scope/limits')
        steps = rec['steps']; need([s['stage'] for s in steps] == ['official_kernel_replay','imported_axiom_audit'] and all(s['returncode'] == 0 for s in steps), 'Both fresh stages completed')
        for step in steps: need(sha(rp.parent / (step['stage'] + '.log')) == step['log_sha256'], 'Original stage log binding')
        need((rp.parent/'official_kernel_replay.log').read_text().strip() == 'replaying ' + row['module'], 'Exact replay target')
        audit_text = 'import ' + row['module'] + '\n' + '\n'.join('#print axioms ' + e for e in eps) + '\n'
        need((rp.parent/'AxiomAudit.lean').read_text() == audit_text, 'Fresh audit query bytes')
        axioms = _audit((rp.parent/'imported_axiom_audit.log').read_bytes(), eps)
        after = protected(plan); need(after == before, 'Protected input changed')
        base.update(status='PASS',official_receipt=str(rp.relative_to(ROOT)),official_receipt_sha256=sha(rp),ordered_axiom_audit=axioms,protected_after=after,official_replays=1,fresh_endpoint_audits=len(eps))
        write(invocation, base)
        print(json.dumps({'status':'PASS','module':row['module'],'receipt':str(invocation),'receipt_sha256':sha(invocation),'official_replays':1,'fresh_endpoint_audits':len(eps)}))
    except BaseException as exc:
        base.update(status='INCOMPLETE_OR_FAILED',error_type=type(exc).__name__,error=str(exc))
        try: base['protected_after'] = protected(plan)
        except BaseException as check_exc: base['protection_error'] = str(check_exc)
        write(invocation, base)
        raise
if __name__ == '__main__': main()
