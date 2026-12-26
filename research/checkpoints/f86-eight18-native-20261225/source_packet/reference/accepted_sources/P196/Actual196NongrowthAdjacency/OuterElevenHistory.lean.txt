import P196.Actual196NongrowthAdjacency.Incoming1000Prefix
import P196.Actual196NongrowthAdjacency.OuterElevenSupport
import P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport

/-!
Status: complete excluded source, pending native verification.
The same canonical number passes through the supplied literal 0001000
history. The accepted forward1000 theorem supplies the second-column
support; no independently chosen coefficient word enters the proof.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenHistory

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport OuterElevenScalarSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The actual seventh-output palindrome supplies Allowed for the SAME
outer-eleven row after the three explicitly assumed nongrowth steps. -/
theorem canonical_0001000_allowed (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL2 : 2 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1))
      (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step (step (step (step (n))))))))) :
    Allowed (Q (columnSum d L) L 1) := by
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step n) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow n d L hcan hcU
  have hcanR : Canonical (step (step n)) (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step n) (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step n)))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step n))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hpref : Incoming1000Prefix.PrefixAllowed (Q (columnSum d L) L 0) (Q (columnSum d L) L 1) := by
    have h := Incoming1000Prefix.canonical_1000_prefix
      (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L hcanQ hL2
      (by rw [← hQrow]; exact hg)
      (by rw [← hQrow]; exact h0)
      (by rw [← hQrow]; exact h1)
      (by rw [← hQrow]; exact h2) hpal
    simpa only [← hQrow] using h
  rcases hpref with hten | heleven
  · have hbad := hten.1
    rw [hQ] at hbad
    omega
  · exact heleven.2

/-- The seven carry decisions are attached to the same ordinary orbit.
No positive-time assumption is needed merely to derive Allowed. -/
theorem numeric_0001000_allowed (n t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit n t) d L) (hL2 : 2 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1))
      (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit n (t + 7))) :
    Allowed (Q (columnSum d L) L 1) := by
  have hp : Palindrome (step (step (step (step (step (step (step (orbit n t)))))))) := by
    simpa only [
      show t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
      orbit] using hpal
  exact canonical_0001000_allowed (orbit n t) d L hcan hL2
    hcU hcT hcR hQ hg h0 h1 h2 hp

#print axioms canonical_0001000_allowed
#print axioms numeric_0001000_allowed

end P196.Actual196NongrowthAdjacency.OuterElevenHistory
