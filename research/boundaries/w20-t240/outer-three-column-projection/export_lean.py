#!/usr/bin/env python3
"""Export concrete three-column traces. Block reuse is witness compression."""
import json
from pathlib import Path
ROOT = Path(__file__).resolve().parent
bulk = json.loads((ROOT/'triple_witness_mask0.json').read_text())['rows'][:80]
defect = json.loads((ROOT/'triple_witness_mask1.json').read_text())['rows'][:80]

def block_text(name, rows):
    out = [f'def {name} : List TripleRow := [']
    for i, r in enumerate(rows):
        x, y, z = r['source']
        fourth = r['fourth'] if r['fourth'] is not None else 0
        inward = r['deeper'] if r['fourth'] is not None else r['tail_carry']
        comma = ',' if i < len(rows)-1 else ']'
        out.append(f'  ⟨{x}, {y}, {z}, {fourth}, {inward}⟩{comma}')
    return '\n'.join(out)

header = '''import P196.W20ScalarT240.Spec

/-! Concrete coherent three-column returns in a necessary relaxation.
These are projected traces, not accepted capsB trajectories. Source triples
are shared between successive rows. Moving edges have an edge-local fourth
coefficient and deeper carry. All internal carry links use the original norm.
The full low exit, scalar boundary, and deeper temporal sharing are omitted.
The search's unverified pair-support pruning is not imported or assumed here.
The two 80-row blocks compress explicit witnesses; the checker evaluates all
240 original time indices and the true 239-to-0 edge. No general trajectory
is assumed 80-periodic.
-/
namespace W20ScalarT240.OuterTriple
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

structure TripleRow where
  x : Nat
  y : Nat
  z : Nat
  fourth : Nat
  inward : Nat
  deriving Repr, DecidableEq, Inhabited

def coeffPrefix (r : TripleRow) : List Nat := [r.x, r.y, r.z]

def tripleEdgeB (t : Nat) (r s : TripleRow) : Bool :=
  let coeffs := if advance t = 1 then coeffPrefix r ++ [r.fourth] else coeffPrefix r
  let low := (norm coeffs (leftLow t (cut t))).1
  let highResult := norm coeffs.reverse r.inward
  let high := highResult.1.reverse
  decide (r.x ≤ 18 ∧ r.y ≤ 18 ∧ r.z ≤ 18 ∧
    s.x ≤ 18 ∧ s.y ≤ 18 ∧ s.z ≤ 18 ∧ r.fourth ≤ 18 ∧ r.inward ≤ 1) &&
  decide (highResult.2 = leftHigh t (cut t)) &&
  (if advance t = 1 then
     decide (low.getD 0 0 + leftHighDigit t (cut t + 19) =
       (leftRow ((t + 1) % 240)).getD (cut t % 20) 0) &&
     decide (coeffPrefix s = [low.getD 1 0 + high.getD 0 0,
       low.getD 2 0 + high.getD 1 0, low.getD 3 0 + high.getD 2 0])
   else if clock t = 0 then
     decide (coeffPrefix s = [low.getD 0 0 + high.getD 0 0,
       low.getD 1 0 + high.getD 1 0, low.getD 2 0 + high.getD 2 0])
   else
     decide (coeffPrefix s = [low.getD 0 0 + leftHighDigit t (cut t + 19),
       low.getD 1 0 + high.getD 0 0, low.getD 2 0 + high.getD 1 0]))

def traceB (rows : List TripleRow) : Bool :=
  decide (rows.length = 240) &&
    (List.range 240).all (fun t =>
      tripleEdgeB t (rows.getD t default) (rows.getD ((t + 1) % 240) default))

def headPatternB (mask : Nat) (rows : List TripleRow) : Bool :=
  decide (rows.length = 240) &&
    (List.range 240).all (fun t =>
      decide ((rows.getD t default).x =
        if t % 80 = 45 ∧ (mask / (2 ^ (t / 80))) % 2 = 1 then 9
        else (leftRow t).getD (cut t % 20) 0))

'''

footer = '''
def selectedBlock (mask lap : Nat) : List TripleRow :=
  if (mask / (2 ^ lap)) % 2 = 1 then defectBlock else bulkBlock

def traceFor (mask : Nat) : List TripleRow :=
  selectedBlock mask 0 ++ selectedBlock mask 1 ++ selectedBlock mask 2

def certificateB (mask : Nat) : Bool :=
  traceB (traceFor mask) && headPatternB mask (traceFor mask)

/-- Every subset of the three independent phase-45 events survives the
explicit three-column relation. This is not a full capsB certificate. -/
theorem all_masks_verified :
    (List.range 8).all certificateB = true := by decide

theorem mask_verified (mask : Nat) (hm : mask < 8) :
    traceB (traceFor mask) = true ∧
      headPatternB mask (traceFor mask) = true := by
  have h := (List.all_eq_true.mp all_masks_verified) mask (List.mem_range.mpr hm)
  simpa only [certificateB, Bool.and_eq_true] using h

/-- The phase-45 alternatives merge in all three retained coefficients, but
their outgoing low carries into the omitted suffix differ. -/
theorem phase45_merge_with_distinct_low_exits :
    tripleEdgeB 45 ⟨4, 7, 11, 0, 1⟩ ⟨9, 15, 3, 0, 0⟩ = true ∧
    tripleEdgeB 45 ⟨9, 7, 1, 0, 1⟩ ⟨9, 15, 3, 0, 0⟩ = true ∧
    (norm [4, 7, 11] (leftLow 45 (cut 45))).2 = 1 ∧
    (norm [9, 7, 1] (leftLow 45 (cut 45))).2 = 0 := by decide

/-- A concrete omitted constraint: the verified scalar tail at width four
makes even this trace's first original edge fail. -/
theorem scalar_width_four_first_edge_fails :
    edgeB 4 0 [17, 3, 1, scalar 0] [11, 4, 5, scalar 1] = false := by decide

#print axioms all_masks_verified
#print axioms mask_verified
#print axioms phase45_merge_with_distinct_low_exits
#print axioms scalar_width_four_first_edge_fails
end W20ScalarT240.OuterTriple
'''

out = ROOT/'P196/W20ScalarT240/TripleWitness.lean'
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(header + block_text('bulkBlock', bulk) + '\n\n' +
               block_text('defectBlock', defect) + '\n' + footer)
print(out)
