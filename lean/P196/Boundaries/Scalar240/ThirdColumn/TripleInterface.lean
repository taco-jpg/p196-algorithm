import P196.Boundaries.Scalar240.ThirdColumn.TripleWitness

/-! Limits of peeling from the explicitly certified three-column relaxation.
These are properties of the concrete projected witness, not a capsB example.
-/
namespace W20ScalarT240.OuterTriple
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def projectedHeadInward (t : Nat) (r : TripleRow) : Nat :=
  let coeffs := if advance t = 1 then coeffPrefix r ++ [r.fourth] else coeffPrefix r
  (norm coeffs.tail.reverse r.inward).2

def peelingMismatchB (t : Nat) (r : TripleRow) : Bool :=
  decide (projectedHeadInward t r ≠ leftHigh t (cut t + 1))

def bulkMismatchTimes : List Nat :=
  (List.range 240).filter (fun t =>
    peelingMismatchB t ((traceFor 0).getD t default))

theorem bulk_witness_has_thirty_inward_mismatches :
    bulkMismatchTimes.length = 30 := by decide

theorem bulk_witness_phase12_inward_mismatch :
    ((traceFor 0).getD 12 default).x = (leftRow 12).getD (cut 12 % 20) 0 ∧
    projectedHeadInward 12 ((traceFor 0).getD 12 default) = 0 ∧
    leftHigh 12 (cut 12 + 1) = 1 := by decide

#print axioms bulk_witness_has_thirty_inward_mismatches
#print axioms bulk_witness_phase12_inward_mismatch
end W20ScalarT240.OuterTriple
