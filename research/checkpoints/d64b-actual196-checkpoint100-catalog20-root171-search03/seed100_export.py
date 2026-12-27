"""Emit a canonical Lean certificate only for a previously checked SAT candidate.
No Lean invocation, proof evaluation, solver call or trajectory calculation occurs here.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
from seed100_common import CASE, STATES, identity, read_exact, read_scope, require, write_json_new

def natural(value):
    require(type(value) is int and value >= 0, "natural literal")
    return str(value)

def nat_array(xs):
    return "#[" + ", ".join(natural(x) for x in xs) + "]"

def bool_array(xs):
    require(all(type(x) is bool for x in xs), "Boolean literals")
    return "#[" + ", ".join("true" if x else "false" for x in xs) + "]"

def state_code(s):
    overflow, low, high, delay, started = s
    if not started:
        return overflow
    if overflow == 0:
        return 2 + 2 * low + high
    return 6 + 10 * (2 * low + high) + max(delay, 0)

def render(witness):
    candidate = witness["candidate"]
    require(candidate["base"] == 10 and candidate["k"] == STATES, "fixed candidate dimensions")
    delta = candidate["delta"]
    finals = candidate["accept"]
    require(len(delta) == STATES and all(len(r) == 19 for r in delta), "complete transitions")
    require(all(type(x) is int and 0 <= x < STATES for r in delta for x in r), "target bounds")
    require(len(finals) == STATES and all(len(r) == 11 for r in finals), "complete finals")
    require(all(type(x) is bool for r in finals for x in r), "final Booleans")
    states = witness["states"]
    codes = [state_code(s) for s in states]
    require(len(codes) == 46 and set(codes) == set(range(46)), "canonical state coding")
    raw = [False] * (STATES * 4)
    for a, monitor in witness["monitor_true"]:
        require(0 <= a < STATES and 0 <= monitor < 4, "monitor witness bounds")
        raw[a * 4 + monitor] = True
    horn = [False] * (46 * STATES * STATES)
    for s, a, b in witness["horn_true"]:
        require(0 <= s < 46 and 0 <= a < STATES and 0 <= b < STATES, "Horn witness bounds")
        horn[(codes[s] * STATES + a) * STATES + b] = True
    pairs = witness["seed_pairs"]
    center = witness["seed_center_coefficient"]
    require(len(pairs) == 23 and all(type(x) is int and 0 <= x < 19 for x in pairs), "full seed pairs")
    require(type(center) is int and 0 <= center < 19 and center % 2 == 0, "full doubled seed center")
    pair_text = "[" + ", ".join(map(natural, pairs)) + "]"
    lines = [
        "import P196.FoldedDFAMonitor.Actual196Checkpoint100",
        "",
        "/-! A generated candidate. Every concrete certificate obligation below",
        "must pass kernel reduction before any Decimal196 conclusion is accepted. -/",
        "namespace Agent104.DFASafety.Actual196Checkpoint100.Candidate20",
        "open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding",
        "open Agent104.DFASafety",
        "set_option Elab.async false",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 4000000",
        "",
        "def transitionData : Array Nat := " + nat_array([x for row in delta for x in row]),
        "def finalData : Array Bool := " + bool_array([x for row in finals for x in row]),
        "def monitorData : Array Bool := " + bool_array(raw),
        "def hornData : Array Bool := " + bool_array(horn),
        "",
        f"def B : BooleanDFA {STATES} where",
        "  positive := by decide",
        "  d a q b := decide (transitionData.getD (a.val * 19 + q.val) 0 = b.val)",
        "  f a z := finalData.getD (a.val * 11 + z.val) false",
        "",
        "def monitorCode : MonitorState → Nat",
        "  | .m0 => 0",
        "  | .m1 => 1",
        "  | .m2 => 2",
        "  | .m3 => 3",
        "",
        "def stateCode (s : State) : Nat :=",
        "  if s.started then",
        "    if s.overflow = 0 then 2 + 2 * s.low + s.high",
        "    else 6 + 10 * (2 * s.low + s.high) + s.delay.toNat",
        "  else s.overflow",
        "",
        f"def raw (a : Fin {STATES}) (m : MonitorState) : Bool :=",
        "  monitorData.getD (a.val * 4 + monitorCode m) false",
        f"def rb (s : State) (a b : Fin {STATES}) : Bool :=",
        f"  hornData.getD ((stateCode s * {STATES} + a.val) * {STATES} + b.val) false",
        "",
        "theorem seed_literal :",
        "    word100 = ⟨" + pair_text + ", some " + natural(center) + "⟩ := by",
        "  decide +kernel",
        "",
        "theorem one_hot : checkOneHot B = true := by decide +kernel",
        "theorem safety : checkSafetyRows B raw = true := by decide +kernel",
        "theorem horn : checkHorn B.toDFA rb = true := by decide +kernel",
        "theorem seed : checkSeed100 B = true := by",
        "  unfold checkSeed100",
        "  rw [seed_literal]",
        "  decide +kernel",
        "",
        "theorem checked : checkCertificate100 B raw rb = true := by",
        "  simp only [checkCertificate100, Bool.and_eq_true, and_assoc]",
        "  exact ⟨one_hot, safety, horn, seed⟩",
        "",
        "theorem decimal196 : Lychrel196.Decimal196Conjecture :=",
        "  checkCertificate100_sound B raw rb checked",
        "",
        "#print axioms seed_literal",
        "#print axioms one_hot",
        "#print axioms safety",
        "#print axioms horn",
        "#print axioms seed",
        "#print axioms checked",
        "#print axioms decimal196",
        "",
        "end Agent104.DFASafety.Actual196Checkpoint100.Candidate20",
        "",
    ]
    return "\n".join(lines)

def emit(scope_path, checked_directory, output_directory):
    _, scope_pin = read_scope(scope_path)
    root = Path(checked_directory)
    report_bytes = (root / "candidate_check.json").read_bytes()
    require(len(report_bytes) < 65536, "check report bound")
    report = json.loads(report_bytes)
    require(report["schema"] == "d64b-seed100-candidate-check-v1" and report["case"] == CASE, "check report")
    require(report["status"] == "PASS_NUMERIC_CANDIDATE_KERNEL_PENDING" and report["scope"] == scope_pin, "checked exact candidate")
    witness_bytes = read_exact(root / "certificate_witness.json", report["witness"], 8 * 1024 * 1024)
    candidate_bytes = read_exact(root / "candidate.json", report["candidate"], 1024 * 1024)
    witness = json.loads(witness_bytes)
    require(witness["candidate"] == json.loads(candidate_bytes), "same full DFA")
    require(witness["case"] == CASE and witness["original_seed_required"] is False, "seed100 witness")
    source = render(witness).encode()
    output = Path(output_directory)
    output.mkdir(parents=True, exist_ok=False)
    with (output / "Candidate20.lean").open("xb") as f:
        f.write(source)
    receipt = {"schema": "d64b-seed100-certificate-source-v1", "case": CASE,
               "scope": scope_pin, "numeric_check": identity(report_bytes),
               "candidate": report["candidate"], "witness": report["witness"],
               "source": identity(source), "lean_invocations": 0,
               "kernel_checked": False, "p196_conclusion": False,
               "required_future_gate": "exact generated source Lean success, seven audits, no sorryAx"}
    write_json_new(output / "certificate_source_receipt.json", receipt)
    return receipt

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--scope", required=True)
    parser.add_argument("--checked", required=True)
    parser.add_argument("--out", required=True)
    a = parser.parse_args()
    emit(a.scope, a.checked, a.out)

if __name__ == "__main__":
    main()
