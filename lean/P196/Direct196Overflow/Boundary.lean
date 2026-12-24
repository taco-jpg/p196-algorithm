import P196.Direct196Overflow.ForwardPrefix
import P196.Direct196Overflow.Prefix11011

namespace Direct196Overflow.Boundary
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection Agent124.PrefixK
open SevenColumnKernel.PalindromeBridge

/-- Necessary alternatives for a hypothetical actual196 overflowing palindrome.
The alternatives do not assert any event exists or decide the196 conjecture. -/
theorem remaining_four_prefixes (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    wordPrefix (columnSum d L) 4 = [11,0,11,0] ∨
    wordPrefix (columnSum d L) 4 = [11,0,11,11] ∨
    wordPrefix (columnSum d L) 4 = [11,11,0,0] := by
  by_cases ht : t + 1 ≤ 100
  · exact False.elim (no_palindrome_through_100 (t + 1) ht hpal)
  obtain ⟨e, W, he, hlow, _⟩ := numeric196_width_bounds t
  have hLW : L = W := (canonical_unique hcan he).1
  have hL : 4 ≤ L := by omega
  let q := columnSum d L
  change wordPrefix q 4 = [11,0,11,0] ∨
    wordPrefix q 4 = [11,0,11,11] ∨
    wordPrefix q 4 = [11,11,0,0]
  have hpvalue : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  obtain ⟨_, hall⟩ := (step_palindrome_iff_overflow d L hcan.1 hcan.2.1
    hcan.2.2.1 hc).mp hpvalue
  have hfour : q 3 = 0 ∨ q 3 = 11 := hall 3 (by omega)
  have hthree : wordPrefix q 3 = [11,0,11] ∨
      wordPrefix q 3 = [11,11,0] :=
    ForwardPrefix.overflowing_palindrome_prefix t L d hcan hc hpal
  rcases hthree with hthree | hthree
  · have hv : q 0 = 11 ∧ q 1 = 0 ∧ q 2 = 11 := by
      simpa [wordPrefix, segment] using hthree
    rcases hfour with hfour | hfour
    · exact Or.inl (by simpa [wordPrefix, segment, hv.1, hv.2.1, hv.2.2, hfour])
    · exact Or.inr (Or.inl (by simpa [wordPrefix, segment, hv.1, hv.2.1, hv.2.2, hfour]))
  · have hv : q 0 = 11 ∧ q 1 = 11 ∧ q 2 = 0 := by
      simpa [wordPrefix, segment] using hthree
    rcases hfour with hfour | hfour
    · exact Or.inr (Or.inr (by simpa [wordPrefix, segment, hv.1, hv.2.1, hv.2.2, hfour]))
    · apply False.elim
      apply Prefix11011.no_196_palindrome_after_prefix t d L hcan hpal
      rw [projectK_long _ _ _ hL]
      change wordPrefix q 4 = [11,11,0,11]
      simp [wordPrefix, segment, hv.1, hv.2.1, hv.2.2, hfour]

#print axioms remaining_four_prefixes
end Direct196Overflow.Boundary
