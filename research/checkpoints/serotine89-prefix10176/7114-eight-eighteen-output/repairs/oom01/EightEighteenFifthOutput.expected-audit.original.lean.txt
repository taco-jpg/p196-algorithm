import P196.Prefix10176.EightEighteenFifthOutput

/-! SOURCE_ONLY_UNCOMPILED. Complete expanded type; all22 named binders applied. -/

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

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
    (hQ3 : Q 3 = 8 ∨ Q 3 = 18) :
    (carry C (W - 4) = 1 ∧ carry F (W - 3) = 1 ∧
      carry C 4 = 1 ∧ carry D 4 = 1 ∧ carry E 4 = 1 ∧ carry F 4 = 0) ∧
    (1 = (C 4 + carry C (W - 5)) / 10 ∧
      D 4 = (C 4 + 1) % 10 + (C 4 + carry C (W - 5)) % 10 ∧
      carry D (W - 4) = (D 4 + carry D (W - 5)) / 10 ∧
      E 4 = (D 4 + 1) % 10 + (D 4 + carry D (W - 5)) % 10 ∧
      carry E (W - 4) = (E 4 + carry E (W - 5)) / 10 ∧
      F 4 = (E 4 + 1) % 10 + (E 3 + carry E (W - 4)) % 10 ∧
      1 = (F 4 + carry F (W - 4)) / 10 ∧
      Q 4 = F 4 % 10 + (F 4 + carry F (W - 4)) % 10 ∧
      carry Q (W - 3) = (Q 4 + carry Q (W - 4)) / 10) ∧
    (9 ≤ F 4 ∧ F 4 ≤ 18 ∧ Q 4 ≤ 17 ∧ carry F (W - 4) ≤ 1) ∧
    (Q 3 = 8 →
      10 ≤ C 4 ∧ C 4 ≤ 13 ∧ carry D (W - 4) = 0 ∧ E 3 = 13 ∧
      F 4 ≤ 13 ∧ Q 4 ≤ 9 ∧ carry Q 4 = 0) ∧
    (Q 3 = 18 →
      14 ≤ C 4 ∧ C 4 ≤ 18 ∧ carry D (W - 4) = 1 ∧ E 3 = 18 ∧
      carry Q 4 = 1) ∧
    (Q 3 = 8 → Q 4 ≠ 0 → Q 4 ≠ 4 → Q 4 ≠ 5 → Q 4 ≠ 9 →
      C 4 ≠ 12 ∧ (Q 4 = 1 ∨ Q 4 = 2 ∨ Q 4 = 3 ∨ Q 4 = 6 ∨ Q 4 = 7) ∧
      carry Q (W - 3) = 0 ∧
      ((C 4 = 10 ∧ D 4 = 2 ∧ E 4 = 6 ∧ F 4 = 10 ∧ Q 4 = 1 ∧
          carry C (W - 5) = 1 ∧ carry D (W - 5) = 1 ∧ carry F (W - 4) = 1 ∧ carry E (W - 4) = 0) ∨
        (C 4 = 11 ∧ D 4 = 3 ∧ E 4 = 7 ∧ F 4 = 11 ∧ Q 4 = 2 + carry F (W - 4) ∧
          carry C (W - 5) = 0 ∧ carry D (W - 5) = 0 ∧ carry E (W - 4) = 0) ∨
        (C 4 = 13 ∧ D 4 = 7 ∧ E 4 = 15 ∧ F 4 = 10 ∧ Q 4 = 1 ∧
          carry C (W - 5) = 0 ∧ carry D (W - 5) = 0 ∧ carry F (W - 4) = 1 ∧ carry E (W - 4) = 1) ∨
        (C 4 = 13 ∧ D 4 = 7 ∧ E 4 = 16 ∧ F 4 = 11 ∧ Q 4 = 2 + carry F (W - 4) ∧
          carry C (W - 5) = 0 ∧ carry D (W - 5) = 1 ∧ carry E (W - 4) = 1) ∨
        (C 4 = 13 ∧ D 4 = 8 ∧ E 4 = 18 ∧ F 4 = 13 ∧ Q 4 = 6 + carry F (W - 4) ∧
          carry C (W - 5) = 1 ∧ carry D (W - 5) = 1 ∧ carry E (W - 4) = 1))) := by
  exact P196.Prefix10176.EightEighteenFifthOutput.physical_eight_eighteen_fifth_output
    (C := C) (D := D) (E := E) (F := F) (Q := Q) (W := W)
    (hW := hW) (haC := haC) (hCD := hCD) (hDE := hDE)
    (hEF := hEF) (hFQ := hFQ) (hzC := hzC) (hzD := hzD)
    (hgE := hgE) (hzF := hzF) (hCp := hCp) (hDp := hDp)
    (hEp := hEp) (hFp := hFp) (hQp := hQp) (hQ3 := hQ3)

#print axioms P196.Prefix10176.EightEighteenFifthOutput.physical_eight_eighteen_fifth_output
