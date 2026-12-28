"""Emit kernel-checkable decimal-step chains from independently replayed witnesses."""
import argparse
import json
from pathlib import Path

from check_chain import step

HEADER = """import P196.Foundations.LychrelDigitSums

namespace FoldedDFAFactorObstruction
open Lychrel196

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

private theorem iterateAccepted (accept : Nat → Prop)
    (closed : ∀ n, accept n → accept (step n)) (n : Nat)
    (start : accept n) (t : Nat) : accept (orbit n t) := by
  induction t with
  | zero => exact start
  | succ t ih => exact closed _ ih

private theorem boundedFuel (digits n acc fuel : Nat)
    (hn : n < 10^digits) (hf : digits ≤ fuel) :
    reverseFuel fuel n acc = reverseFuel digits n acc := by
  induction digits generalizing n acc fuel with
  | zero =>
    have hz : n = 0 := by simpa using hn
    subst n
    cases fuel <;> rfl
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      by_cases h : n = 0
      · simp [reverseFuel, h]
      · have small : n / 10 < 10^k := by
          rw [Nat.pow_succ] at hn
          omega
        have enough : k ≤ f := by omega
        simpa only [reverseFuel, h, if_false] using
          ih (n / 10) (10 * acc + n % 10) f small enough

private theorem boundedReverse (n k : Nat) (h : n < 10^k) (hn : k ≤ n) :
    reverse10 n = reverseFuel k n 0 :=
  boundedFuel k n 0 n h hn

private theorem boundedStep (n k : Nat) (h : n < 10^k) (hn : k ≤ n) :
    step n = n + reverseFuel k n 0 :=
  congrArg (n + ·) (boundedReverse n k h hn)

private theorem advance (n t a b : Nat)
    (start : orbit n t = a) (next : step a = b) :
    orbit n (t+1) = b := by
  rw [orbit, start, next]

"""


def emit(name, report, evidence):
    rows=evidence["rows"]
    last=int(rows[-1]["ordinary"])
    length=report["steps"]
    for i,row in enumerate(rows[:-1]):
        print(f"private theorem {name}_successor_{i} :\n"
              f"    step {row['ordinary']} = {row['successor']} := by\n"
              f"  rw [boundedStep {row['ordinary']} {len(row['ordinary'])} (by decide) (by decide)]\n"
              "  decide +kernel\n")
    history=[last]
    for i in range(length):
        history.append(step(history[-1]))
        print(f"private theorem {name}_move_{i} :\n"
              f"    step {history[-2]} = {history[-1]} := by\n"
              f"  rw [boundedStep {history[-2]} {len(str(history[-2]))} (by decide) (by decide)]\n"
              "  decide +kernel\n")
    assert str(history[-1])==evidence["palindrome"]
    print(f"theorem {name}_terminates : Palindrome (orbit {last} {length}) := by")
    print(f"  have h0 : orbit {last} 0 = {last} := rfl")
    for i in range(length):
        print(f"  have h{i+1} := advance {last} {i} _ _ h{i} {name}_move_{i}")
    print(f"  rw [h{length}]\n  unfold Palindrome\n"
          f"  rw [boundedReverse {history[-1]} {len(str(history[-1]))} (by decide) (by decide)]\n"
          "  decide +kernel\n")
    print(f"theorem {name} (accept : Nat → Prop)\n"
          "    (seed : accept 196)\n"
          "    (closed : ∀ n, accept n → accept (step n))\n"
          "    (safe : ∀ n, accept n → ¬ Palindrome n)")
    state=f"orbit 196 {report['index']}"
    for i,row in enumerate(rows):
        print(f"    (alias{i} : accept ({state}) → accept {row['ordinary']})")
        state=row["successor"]
    print("    : False := by")
    print(f"  have h0 := alias0 (iterateAccepted accept closed 196 seed {report['index']})")
    for i in range(1,len(rows)):
        print(f"  have h{i} := alias{i} (by simpa only [{name}_successor_{i-1}] using closed _ h{i-1})")
    print(f"  exact safe _ (iterateAccepted accept closed {last} h{len(rows)-1} {length}) {name}_terminates\n")
    print(f"#print axioms {name}\n")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    a=p.parse_args()
    print(HEADER,end="")
    for name,report,evidence in (("factors","closure-wide2-6.json","witness2.json"),
        ("phased_factors","closure-parity2-6.json","witness-phase.json")):
        emit(name,json.loads((a.directory/report).read_text()),json.loads((a.directory/evidence).read_text()))
    print("end FoldedDFAFactorObstruction")
