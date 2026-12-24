import P196.Boundaries.V3Junctions.MovingRecharge.PostConversion

/-! Deterministic continuation of the one retained repaired cap,
ending at the next common 24-phase background. This is not a seed/parameter
search. Every chosen finite factorization is checked as a full list identity;
no generic correctness premise about the trimming helpers is used. -/
namespace V3MovingCarryFailure.Trace
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def stripNines : List Nat → Nat × List Nat
  | [] => (0, [])
  | x :: xs => if x = 9 then
      let z := stripNines xs
      (z.1 + 1, z.2)
    else (0, x :: xs)

def trimV (V R : List Nat) : Nat → Nat × List Nat
  | 0 => (0, R)
  | n + 1 =>
    if V.length < R.length ∧ R.reverse.take V.length = V.reverse then
      let z := trimV V (R.take (R.length - V.length)) n
      (z.1 + 1, z.2)
    else (0, R)

def advance (t : Nat) (R : List Nat) : Nat × Nat × List Nat :=
  let body := capNext t R ++ capPort t R
  let head := stripNines body
  let tail := trimV (V (t + 1)) head.2 body.length
  (head.1, tail.1, tail.2)

def row : Nat → List Nat
  | 0 => repaired
  | n + 1 => (advance (11 + n) (row n)).2.2

def snapshot (n : Nat) :=
  let t := 11 + n
  let a := advance t (row n)
  (t, row n, highCarry t (row n), a.1, a.2.1, a.2.2)

theorem trace_bounds : ∀ n : Fin 18, row n.val ≠ [] ∧
    ∀ x ∈ row n.val, x ≤ 18 := by decide +kernel

theorem trace_factorization : ∀ n : Fin 17,
    capNext (11 + n.val) (row n.val) ++ capPort (11 + n.val) (row n.val) =
      List.replicate (advance (11 + n.val) (row n.val)).1 9 ++
        (row (n.val + 1) ++
          rp (V (12 + n.val)) (advance (11 + n.val) (row n.val)).2.1) := by
  decide +kernel

theorem trace_trim_schedule :
    (List.range 17).map (fun n => (advance (11 + n) (row n)).2.1) =
      [1,1,1,1,1,1,0,1,1,1,1,0,1,1,1,0,1] := by decide +kernel

theorem trace_emission_schedule :
    (List.range 17).map (fun n => (advance (11 + n) (row n)).1) =
      [0,0,0,0,0,0,0,0,0,0,3,0,0,0,1,0,0] := by decide +kernel

theorem trace_high_carries :
    (List.range 17).map (fun n => highCarry (11 + n) (row n)) =
      [0,0,1,0,1,1,0,0,1,1,0,0,1,0,1,0,1] := by decide +kernel

theorem trace_no_refund : ∀ n : Fin 17,
    (advance (11 + n.val) (row n.val)).2.1 ≤ 1 := by decide +kernel

theorem trace_not_return : row 17 ≠ R2 := by decide +kernel

/-- Under this precise conditional RIGHT continuation, the 24-step block
from4 through27 is two inner tiles short of a nondecreasing V ledger. The
LEFT future contracts are separate obligations; this is not a global no-go. -/
theorem trace_counter_deficit :
    6 + ((List.range 17).map (fun n => (advance (11 + n) (row n)).2.1)).sum +
      ((List.range 24).map (fun n => pC (4 + n))).sum + 2 = 2 * 24 := by
  decide +kernel

#print axioms trace_bounds
#print axioms trace_factorization
#print axioms trace_trim_schedule
#print axioms trace_emission_schedule
#print axioms trace_high_carries
#print axioms trace_no_refund
#print axioms trace_not_return
#print axioms trace_counter_deficit
end V3MovingCarryFailure.Trace
