import P196.Direct196Nongrowth.ThreeStepCanonical
import P196.Direct196Nongrowth.IncomingNineHigh

/-!
# Actual ancestry for every high second coefficient of a 110 terminal history

The complete first successor is represented at its actual nextWidth.
The accepted three-step prefix theorem and the exact incoming-nine-high
classification apply to every high second coefficient, with no fixed
value assumed. Each represented word belongs to the same ordinary orbit.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry OverflowCarryNormalization Lychrel196

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- If the second and third actual additions overflow and the fourth
output is palindromic, its first successor begins with nine and a high
coefficient. The original complete source has exactly the stated incoming
branch. The original first addition's carry is retained in the conclusion. -/
theorem canonical_nine_high_fourth_palindrome_ancestry
    (n : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hsecond : carry (nextColumns r L) (nextWidth r L) = 1)
    (hthird : carry (nextColumns (nextColumns r L) (nextWidth r L))
      (nextWidth r L + 1) = 1)
    (hpal : Palindrome (orbit n 4)) :
    let a := nextColumns r L 1
    2 ≤ L ∧ nextColumns r L 0 = 9 ∧ 10 ≤ a ∧ a ≤ 18 ∧
      ((carry r L = 0 ∧ r 0 = 4 ∧ r 1 = 10 + a / 2 ∧
        carry r (L - 2) = a % 2 ∧ a ≤ 17) ∨
       (carry r L = 1 ∧ r 0 = 18 ∧
        (r 1 = a ∨ (r 1 = a - 9 ∧ a ≤ 17)))) := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) r
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e, he, her⟩ := iterPairs_representation n d r L 1 hcan hrep
  change Canonical (orbit n 1) e (nextWidth r L) at he
  change ∀ i, i < nextWidth r L →
    columnSum e (nextWidth r L) i = nextColumns r L i at her
  have hpal' : Palindrome (orbit (orbit n 1) 3) := by
    rw [← LychrelCertificates.orbit_add]
    exact hpal
  obtain ⟨hwide, hhead, hlo⟩ := canonical_two_overflows_third_palindrome_prefix
    (orbit n 1) e (nextColumns r L) (nextWidth r L) he her hsecond hthird hpal'
  have haNext := NormalizationBridge.admissible_next r L ha
  have hhi := haNext.2.2.1 1 hwide
  have hthree : 3 ≤ nextWidth r L := by
    by_cases htwo : nextWidth r L = 2
    · have hs := haNext.2.2.2.1 0 haNext.1
      rw [show nextWidth r L - 1 - 0 = 1 by omega] at hs
      omega
    · omega
  have hwidthBound : nextWidth r L ≤ L + 1 := by
    unfold nextWidth
    split <;> omega
  have hL : 2 ≤ L := by omega
  have hbranches := incoming_nine_high r L (nextColumns r L 1)
    ha hL hlo hhi hhead rfl
  exact ⟨hL, hhead, hlo, hhi, hbranches⟩

/-- The all-high incoming classification at every actual clock of the
196 orbit. The complete source representation is explicitly tied to
`orbit 196 t`, while the palindromic endpoint remains `orbit 196 (t + 4)`. -/
theorem actual196_nine_high_fourth_palindrome_ancestry
    (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hsecond : carry (nextColumns r L) (nextWidth r L) = 1)
    (hthird : carry (nextColumns (nextColumns r L) (nextWidth r L))
      (nextWidth r L + 1) = 1)
    (hpal : Palindrome (orbit 196 (t + 4))) :
    let a := nextColumns r L 1
    2 ≤ L ∧ nextColumns r L 0 = 9 ∧ 10 ≤ a ∧ a ≤ 18 ∧
      ((carry r L = 0 ∧ r 0 = 4 ∧ r 1 = 10 + a / 2 ∧
        carry r (L - 2) = a % 2 ∧ a ≤ 17) ∨
       (carry r L = 1 ∧ r 0 = 18 ∧
        (r 1 = a ∨ (r 1 = a - 9 ∧ a ≤ 17)))) := by
  have hpal' : Palindrome (orbit (orbit 196 t) 4) := by
    rw [← LychrelCertificates.orbit_add]
    exact hpal
  exact canonical_nine_high_fourth_palindrome_ancestry
    (orbit 196 t) d r L hcan hrep hsecond hthird hpal'

#print axioms canonical_nine_high_fourth_palindrome_ancestry
#print axioms actual196_nine_high_fourth_palindrome_ancestry

end Direct196Nongrowth
