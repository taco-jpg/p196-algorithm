import P196.OriginalMotifScalarProductiveCutStock

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarProductiveEscape
open P196.OriginalMotifScalarAliasPrefix
open P196.OriginalMotifScalarAliasTerminalExit
open P196.OriginalMotifStrictRightResource


set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0),
    ∃ j, ∃ hj : j < p, ∃ q : Nat,
      (q = 6 ∨ q = 12) ∧ (f j).motif = [q] ∧
      (e j hj).overflow = 1 ∧
      ((q = 6 ∧ 0 < centralDefect (f j)) ∨
       (q = 12 ∧ centralDefect (f j) < 0)) ∧
      ∃ R0 : List Nat,
        (f j).right = motifPower [q] (frontStock q (f j).right) ++
          ((if q = 6 then 15 else 3) :: R0) ∧
      ∃ P : List Nat,
        (∀ z : Nat, z ∈ P → z = q ∨ z = (if q = 6 then 15 else 3)) ∧
        frontStock q (f j).right < P.length ∧
        (e j hj).rightAdded + frontStock (18-q) (f (j+1)).right = P.length ∧
        ((∃ (r : Nat) (R : List Nat) (u v : State) (Y : List Nat),
          (f j).right = P ++ (r :: R) ∧
          r ≠ q ∧ r ≠ (if q = 6 then 15 else 3) ∧
          (e j hj).outRight = motifPower [18-q] P.length ++
            (emit u r v.high :: Y) ∧
          PairPath (e j hj).port P (motifPower [18-q] P.length) u ∧
          Transition u r v ∧ PairPath v R Y (e j hj).finish ∧
          emit u r v.high ≠ 18-q ∧
          u.overflow = 1 ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
          u.delay = Int.ofNat ((if q = 6 then 6 else 3) - u.low + u.high)) ∨
         ∃ c y : Nat,
          (f j).right = P ∧ (f j).center = some c ∧ c ≠ q ∧
          (e j hj).outRight = motifPower [18-q] P.length ∧
          PairPath (e j hj).port P (motifPower [18-q] P.length)
            (e j hj).finish ∧
          terminalExtra (e j hj).finish (f j).center = some y ∧ y ≠ 18-q ∧
          (f (j+1)).center = none ∧
          (e j hj).finish.overflow = 1 ∧
          (e j hj).finish.low ≤ 1 ∧ (e j hj).finish.high ≤ 1 ∧
          (e j hj).finish.delay =
            Int.ofNat ((if q = 6 then 6 else 3) -
              (e j hj).finish.low + (e j hj).finish.high) ∧
          Terminal (e j hj).finish (f j).center) :=
  P196.OriginalMotifScalarProductiveCutStock.returned_scalar_productive_cut_stock

#print axioms P196.OriginalMotifScalarProductiveCutStock.returned_scalar_productive_cut_stock
