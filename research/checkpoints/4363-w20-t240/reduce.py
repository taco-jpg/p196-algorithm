#!/usr/bin/env python3
"""Eliminate Lean-forced tail variables while preserving all original equations.

This is the same W23/T240 domain as the archived timeout, with a different
representation. No completeness claim is inferred from a solver outcome.
"""
import argparse, hashlib, json, pathlib, sys, time
HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = ROOT / "calculation/renewal_synthesis_20261221/resume_certificate"
sys.path.insert(0, str(SOURCE))
import z3
from moving_scalar_seam import build, check_local, check_rooted_model, charge_gate

def substitute_solver(original, substitutions, timeout):
    reduced = z3.SolverFor("QF_BV")
    reduced.set(timeout=int(timeout * 1000))
    constraints = [z3.simplify(z3.substitute(a, *substitutions)) for a in original.assertions()]
    reduced.add(*[a for a in constraints if not z3.is_true(a)])
    return reduced

def extract_model(model, substitutions, X, C, H):
    def value(v):
        return model.eval(z3.substitute(v, *substitutions), model_completion=True)
    return dict(
        junction=[[value(v).as_long() for v in row] for row in X],
        low_carries=[[int(z3.is_true(value(v))) for v in row] for row in C],
        high_carries=[[int(z3.is_true(value(v))) for v in row] for row in H])

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--width", type=int, default=23)
    p.add_argument("--timeout", type=int, default=900)
    p.add_argument("--out", required=True)
    p.add_argument("--control", action="store_true")
    a = p.parse_args()
    fixture = json.loads((SOURCE / "w20_scalar_fixture.json").read_text())
    left = fixture["left_rows"][0]
    if a.control:
        T, mask, right, width = 40, [1,0], left, 3
    else:
        T, mask, right, width = 240, [1,0,0,0], [8], a.width
    clock = [1,0]
    out = pathlib.Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    original, X, C, H, LB, RB, cuts = build(10, left, right, clock, mask, T, width, a.timeout)
    parent_formula = original.to_smt2()
    substitutions = []
    if a.control:
        # Known identical-W20 positive field, used only to check exact
        # substitution/model recovery against the original integer equations.
        for t in range(T):
            for i in range(width):
                v = LB["rows"][t][(cuts[t]+i)%20]
                substitutions.append((X[t][i], z3.BitVecVal(v, X[t][i].size())))
    else:
        # caps_scalar_tail, all240 phases. No even low carry is fixed.
        for t in range(T):
            s = RB["rows"][t][0]
            substitutions.append((X[t][-1], z3.BitVecVal(s, X[t][-1].size())))
            if t%2:
                # caps_odd_tail_carry: C[t][width-1] is exactly the carry
                # after normalizing the source prefix before its last cell.
                substitutions.append((C[t][width-1], z3.BoolVal(bool(RB["low"][t][0]))))
    solver = substitute_solver(original, substitutions, a.timeout)
    formula = solver.to_smt2()
    out.with_suffix(".parent.smt2").write_text(parent_formula)
    out.with_suffix(".smt2").write_text(formula)
    receipt = dict(
        status="UNDECIDED", base=10, period=T, width=width,
        clock=clock, mask=mask, left_word=left, right_word=right,
        control=a.control, control_kind="identical-W20-field" if a.control else None,
        left_shift=cuts[-1], left_tile_gain=cuts[-1]//20,
        parent_formula_sha256=hashlib.sha256(parent_formula.encode()).hexdigest(),
        formula_sha256=hashlib.sha256(formula.encode()).hexdigest(),
        substituted_variables=len(substitutions),
        original_assertions=len(original.assertions()),
        reduced_assertions=len(solver.assertions()),
        build_seconds=time.monotonic()-start, z3=z3.get_version_string(),
        verified_cut_source="a351479a348b329da35aec31b55f87ca101a9594",
        verified_cut_theorems=["W20ScalarT240.caps_scalar_tail",
                               "W20ScalarT240.caps_odd_tail_carry"],
        scope="Same complete original physical predicate with Lean-forced variable substitution; no new coverage, width peeling, or verdict.")
    if not a.control:
        receipt.update(scalar_gain=0, minimum_scalar_length=2,
            charge_gate=charge_gate(10,left,right,clock,mask,T))
        # Exact original input remains the archived one; fail before solving
        # if any formula byte unexpectedly differs at the pinned source/version.
        expected="e710fd36dc159a7bfef6a29cc898fa206b2c01c0d8c0ba2c4452d5f74a3029fd"
        if width==23 and receipt["parent_formula_sha256"]!=expected:
            raise RuntimeError("Original W23 input changed; inspect before solving.")
    out.write_text(json.dumps(receipt,indent=2)+"\n")
    start=time.monotonic()
    answer=solver.check()
    receipt.update(status=str(answer).upper(),solve_seconds=time.monotonic()-start)
    if answer==z3.sat:
        receipt.update(extract_model(solver.model(),substitutions,X,C,H))
        receipt["validation_status"]="PENDING"
        # Save the actual candidate BEFORE any independent check can raise.
        out.write_text(json.dumps(receipt,indent=2)+"\n")
        try:
            receipt["original_integer_equations_validated"]=check_local(receipt)
            if not a.control:
                receipt["whole_rooted_checks"]=check_rooted_model(receipt,fixture)
            receipt["validation_status"]="PASS"
        except Exception as error:
            receipt["validation_status"]="FAILED"
            receipt["validation_exception"]=repr(error)
            out.write_text(json.dumps(receipt,indent=2)+"\n")
            raise
    elif answer==z3.unknown:
        receipt["reason_unknown"]=solver.reason_unknown()
    if a.control and answer!=z3.sat:
        raise RuntimeError("Known positive field control failed.")
    out.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items()
        if k not in ("junction","low_carries","high_carries")},sort_keys=True))

if __name__=="__main__":
    main()
