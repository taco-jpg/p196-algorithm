#!/usr/bin/env python3
"""Run the exact existing moving-seam formula at the new nondepleting T240 target."""
import argparse, hashlib, json, pathlib, sys, time
HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = ROOT / "calculation/renewal_synthesis_20261221/resume_certificate"
sys.path.insert(0, str(SOURCE))
import z3
from moving_scalar_seam import build, check_local, check_rooted_model, charge_gate

p = argparse.ArgumentParser()
p.add_argument("--width", type=int, required=True)
p.add_argument("--timeout", type=int, default=120)
p.add_argument("--out", required=True)
a = p.parse_args()
fixture = json.loads((SOURCE / "w20_scalar_fixture.json").read_text())
T, mask, clock = 240, [1,0,0,0], [1,0]
start = time.monotonic()
S, X, C, H, LB, RB, cuts = build(10, fixture["left_rows"][0], [8],
    clock, mask, T, a.width, a.timeout)
formula = S.to_smt2()
out = pathlib.Path(a.out)
out.parent.mkdir(parents=True, exist_ok=True)
out.with_suffix(".smt2").write_text(formula)
receipt = dict(status="UNDECIDED", width=a.width, period=T, base=10,
    clock=clock, mask=mask, left_word=fixture["left_rows"][0], right_word=[8],
    left_shift=60, left_tile_gain=3, scalar_gain=0, minimum_scalar_length=2,
    formula_sha256=hashlib.sha256(formula.encode()).hexdigest(),
    z3=z3.get_version_string(), build_seconds=time.monotonic()-start,
    scope="Exact fixed-width closed T240 window, two carry exits, full239-to0; no global theorem asserted.")
receipt["charge_gate"] = charge_gate(10, fixture["left_rows"][0], [8], clock, mask, T)
out.write_text(json.dumps(receipt, indent=2)+"\n")
start = time.monotonic()
answer = S.check()
receipt.update(status=str(answer).upper(), solve_seconds=time.monotonic()-start)
if answer == z3.sat:
    M = S.model()
    receipt["junction"] = [[M.eval(v).as_long() for v in row] for row in X]
    receipt["low_carries"] = [[int(z3.is_true(M.eval(v))) for v in row] for row in C]
    receipt["high_carries"] = [[int(z3.is_true(M.eval(v))) for v in row] for row in H]
    receipt["local_validated"] = check_local(receipt)
    receipt["whole_word_validation_count"] = check_rooted_model(receipt, fixture)
elif answer == z3.unknown:
    receipt["reason_unknown"] = S.reason_unknown()
out.write_text(json.dumps(receipt, indent=2)+"\n")
print(json.dumps({k:v for k,v in receipt.items() if k not in ("junction","low_carries","high_carries")},sort_keys=True))
