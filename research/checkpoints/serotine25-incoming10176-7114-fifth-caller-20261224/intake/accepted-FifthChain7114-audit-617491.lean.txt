import P196.Prefix10176.FifthChain7114

/-! SOURCE_ONLY_UNCOMPILED. Complete imported expected type; all22 actual-history binders applied. -/

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example
    (C D E F Q : Nat → Nat) (W : Nat)
    (hW : 5 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hEF : PhysicalStep E F W (W + 1))
    (hFQ : PhysicalStep F Q (W + 1) (W + 1))
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hgE : carry E W = 1) (hzF : carry F (W + 1) = 0)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hFp : F 0 = 5 ∧ F 1 = 8 ∧ F 2 = 13)
    (hQp : Q 0 = 10 ∧ Q 1 = 17 ∧ Q 2 = 6)
    (hQ3 : Q 3 = 8 ∨ Q 3 = 9 ∨ Q 3 = 17 ∨ Q 3 = 18) :
    10 ≤ C 4 ∧
      ((C 3 = 16 ∧ Q 3 = 9 ∧ 11 ≤ C 4 ∧ C 4 ≤ 14) ∨
       (C 3 = 17 ∧ Q 3 = 8 ∧ 10 ≤ C 4 ∧ C 4 ≤ 13) ∨
       (C 3 = 17 ∧ Q 3 = 9 ∧ 14 ≤ C 4 ∧ C 4 ≤ 17) ∨
       (C 3 = 18 ∧ Q 3 = 17 ∧ (C 4 = 14 ∨ C 4 = 16)) ∨
       (C 3 = 18 ∧ Q 3 = 18 ∧ 14 ≤ C 4 ∧ C 4 ≤ 18)) := by
  exact P196.Prefix10176.FifthChain7114.physical_fifth_chain_correlations
    (C := C) (D := D) (E := E) (F := F)
    (Q := Q) (W := W) (hW := hW) (haC := haC)
    (hCD := hCD) (hDE := hDE) (hEF := hEF) (hFQ := hFQ)
    (hzC := hzC) (hzD := hzD) (hgE := hgE) (hzF := hzF)
    (hCp := hCp) (hDp := hDp) (hEp := hEp) (hFp := hFp)
    (hQp := hQp) (hQ3 := hQ3)

#print axioms P196.Prefix10176.FifthChain7114.physical_fifth_chain_correlations
