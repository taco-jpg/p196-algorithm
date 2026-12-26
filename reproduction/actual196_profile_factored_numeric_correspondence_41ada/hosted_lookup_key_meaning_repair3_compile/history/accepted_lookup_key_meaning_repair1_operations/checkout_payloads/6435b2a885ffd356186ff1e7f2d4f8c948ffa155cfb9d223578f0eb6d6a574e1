#!/usr/bin/env python3
"""Replay one newly compiled anchored-successor module exactly once, then audit it."""
import argparse, hashlib, importlib.util, json, os, pathlib, re, sys
ROOT = pathlib.Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'anchored_successor_normalization'
G = D / 'official_gate'
B = D / 'native/lean'
T = D / 'toolchain/lean-4.19.0-linux'
C = D / 'toolchain/p196-checker-4265/bin/lean4checker'
PLAN_SHA = 'c257e11c543d7d372c09298cb2d5a21fa8c8cb044592a64be759b8251d48eb9f'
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

def protected(plan):
    out = {}
    for path, pin in plan['files'].items():
        p = ROOT / path
        need(p.is_file() and sha(p) == pin['sha256'] and p.stat().st_size == pin['bytes'], 'Evidence pin: ' + path)
        out[path] = pin['sha256']
    rest = json.loads((D / 'recovery/accepted_imports_restoration.json').read_bytes())
    need(rest['status'] == 'PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS' and rest['module_count'] == 42, 'Import restoration scope')
    need(rest['compile_calls'] == rest['kernel_replays'] == rest['ledger_writes'] == 0, 'Restoration must not infer new acceptance')
    for row in rest['protected_files']:
        p = pathlib.Path(row['path'])
        need(p.is_file() and sha(p) == row['sha256'] and p.stat().st_size == row['bytes'], 'Changed accepted import: ' + str(p))
        out[str(p.relative_to(ROOT))] = row['sha256']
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
    ap = argparse.ArgumentParser(); ap.add_argument('name', choices=['Permutation','OriginalInvariant','PrefixSeen','NativeConstraintTransport']); args = ap.parse_args()
    pp = G / 'plan.json'; hp = G / 'replay_owned_module.py'
    need(sha(pp) == PLAN_SHA and sha(hp) == HELPER_SHA, 'Frozen plan/helper')
    plan = json.loads(pp.read_bytes())
    need(plan['module_count'] == 4 and plan['endpoint_count'] == 16 and len(plan['modules']) == 4, 'Owned scope')
    row = next(r for r in plan['modules'] if r['name'] == args.name)
    review = json.loads((G / 'independent_replay_review.json').read_bytes())
    need(review['status'] == 'PASS_FOUR_MODULE_FIRST_REPLAY_SOURCE_REVIEW' and review['plan_sha256'] == PLAN_SHA and review['wrapper_sha256'] == sha(pathlib.Path(__file__)) and review['helper_sha256'] == HELPER_SHA, 'Independent execution-boundary review')
    before = protected(plan)
    history = G / 'transport_kernel_verification' / args.name
    need(not list(history.glob('attempt_*')), 'Prior attempt exists; preserve its stages and review any recovery separately')
    repair = pathlib.Path('/tmp/p196_41ada_runtime_io_repair')
    need(not repair.exists() or (repair.is_dir() and not any(repair.iterdir())), 'Unpinned shared-library repair directory')
    os.environ['LEAN_SYSROOT'] = str(T)
    spec = importlib.util.spec_from_file_location('anchored_first_official_helper', hp)
    helper = importlib.util.module_from_spec(spec); spec.loader.exec_module(helper)
    helper.R, helper.D, helper.B, helper.T, helper.C = ROOT, G, B, T, C
    helper.NS = 'P196.FoldedDFAMonitor.AnchoredSuccessorOrder.'
    helper.TARGETS = {args.name: ('AnchoredSuccessorOrder', row['endpoints'], row['source_sha256'], row['object_sha256'])}
    expected_closure = helper.closure(row['module'])
    allowed = {r['module']: {'source':r['source_sha256'],'object':r['object_sha256']} for r in plan['modules']}
    restoration = json.loads((D / 'recovery/accepted_imports_restoration.json').read_bytes())
    for pins in restoration['modules']:
        objects = [p for p in pins['files'] if p['path'].endswith('.olean')]
        need(len(objects) == 1, 'One exact object per accepted import')
        allowed[pins['module']] = {'source':pins['source_sha256'],'object':objects[0]['sha256']}
    need(all(allowed.get(m) == pins for m,pins in expected_closure.items()), 'Exact transitive source/object closure')
    invocation = G / 'invocations' / (args.name + '.json')
    need(not invocation.exists(), 'Prior wrapper invocation exists')
    base = {'schema':'p196-anchored-successor-first-replay-invocation-v1','status':'RUNNING','module':row['module'],'plan_sha256':PLAN_SHA,'wrapper_sha256':sha(pathlib.Path(__file__)),'helper_sha256':HELPER_SHA,'LEAN_SYSROOT':str(T),'expected_closure':expected_closure,'protected_before':before,'source_recompile':False,'accepted_import_replays':0}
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
