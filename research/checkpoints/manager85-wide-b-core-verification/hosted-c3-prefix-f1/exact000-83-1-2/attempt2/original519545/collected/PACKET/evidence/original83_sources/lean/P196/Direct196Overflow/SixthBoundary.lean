import P196.Direct196Overflow.Boundary
import P196.Direct196Overflow.Prefix10101Sixth
import P196.Direct196Overflow.Prefix1100Sixth
import P196.Direct196Overflow.DigitBoundary

/-! Necessary six-column and leading-digit alternatives for a hypothetical
actual196 overflowing palindrome. All finite ancestry certificates are
consumed with their exact ordinary source and actual width. -/
namespace Direct196Overflow.SixthBoundary
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Agent124.PrefixK Agent124.PrefixL

private theorem source_width_six (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hpal : Palindrome (orbit 196 (t+1))) : 6≤L := by
  have ht : ¬t+1≤100 := fun ht => no_palindrome_through_100 (t+1) ht hpal
  obtain ⟨e,W,he,hlow,_⟩ := numeric196_width_bounds t
  have hLW : L=W := (canonical_unique hcan he).1
  omega

/-- The five new sixth-column exclusions leave exactly these three necessary
alternatives. Their occurrence is not asserted. Actual final carry1 and the
actual palindromic successor are retained. -/
theorem remaining_three_six_prefixes (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (orbit 196 (t+1))) :
    wordPrefix (columnSum d L) 6=[11,0,11,0,0,0] ∨
    wordPrefix (columnSum d L) 6=[11,0,11,0,0,11] ∨
    wordPrefix (columnSum d L) 6=[11,11,0,0,0,0] := by
  have hL := source_width_six t L d hcan hpal
  let q := columnSum d L
  change wordPrefix q 6=[11,0,11,0,0,0] ∨
    wordPrefix q 6=[11,0,11,0,0,11] ∨
    wordPrefix q 6=[11,11,0,0,0,0]
  have hpvalue : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  obtain ⟨_,hall⟩ := (step_palindrome_iff_overflow d L hcan.1
    hcan.2.1 hcan.2.2.1 hc).mp hpvalue
  have hcell4 : q 4=0 ∨ q 4=11 := hall 4 (by omega)
  have hcell5 : q 5=0 ∨ q 5=11 := hall 5 (by omega)
  have hstart := Boundary.remaining_two_four_prefixes t L d hcan hc hpal
  change wordPrefix q 4=[11,0,11,0] ∨ wordPrefix q 4=[11,11,0,0] at hstart
  rcases hstart with hstart | hstart
  · have hv : q 0=11 ∧ q 1=0 ∧ q 2=11 ∧ q 3=0 := by
      simpa [wordPrefix,segment] using hstart
    rcases hcell4 with hcell4 | hcell4
    · rcases hcell5 with hcell5 | hcell5
      · exact Or.inl (by
          simp [wordPrefix,segment,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,hcell4,hcell5])
      · exact Or.inr (Or.inl (by
          simp [wordPrefix,segment,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,hcell4,hcell5]))
    · rcases hcell5 with hcell5 | hcell5
      · apply False.elim
        apply Prefix10101Sixth.no_196_palindrome_after_prefix t d L ⟨0,by decide⟩ hcan hpal
        rw [projectK_long _ _ _ hL]
        change wordPrefix q 6=[11,0,11,0,11,0]
        simp [wordPrefix,segment,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,hcell4,hcell5]
      · apply False.elim
        apply Prefix10101Sixth.no_196_palindrome_after_prefix t d L ⟨1,by decide⟩ hcan hpal
        rw [projectK_long _ _ _ hL]
        change wordPrefix q 6=[11,0,11,0,11,11]
        simp [wordPrefix,segment,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,hcell4,hcell5]
  · have hv : q 0=11 ∧ q 1=11 ∧ q 2=0 ∧ q 3=0 := by
      simpa [wordPrefix,segment] using hstart
    rcases hcell4 with hcell4 | hcell4
    · rcases hcell5 with hcell5 | hcell5
      · exact Or.inr (Or.inr (by
          simp [wordPrefix,segment,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,hcell4,hcell5]))
      · apply False.elim
        apply Prefix1100Sixth.no_196_palindrome_after_prefix t d L ⟨0,by decide⟩ hcan hpal
        rw [projectK_long _ _ _ hL]
        change wordPrefix q 6=[11,11,0,0,0,11]
        simp [wordPrefix,segment,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,hcell4,hcell5]
    · rcases hcell5 with hcell5 | hcell5
      · apply False.elim
        apply Prefix1100Sixth.no_196_palindrome_after_prefix t d L ⟨1,by decide⟩ hcan hpal
        rw [projectK_long _ _ _ hL]
        change wordPrefix q 6=[11,11,0,0,11,0]
        simp [wordPrefix,segment,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,hcell4,hcell5]
      · apply False.elim
        apply Prefix1100Sixth.no_196_palindrome_after_prefix t d L ⟨2,by decide⟩ hcan hpal
        rw [projectK_long _ _ _ hL]
        change wordPrefix q 6=[11,11,0,0,11,11]
        simp [wordPrefix,segment,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,hcell4,hcell5]

/-- The same alternatives as leading digits of the actual palindromic
successor. The existing full-palindrome reflection helper is reused unchanged. -/
theorem remaining_three_digit_prefixes (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (orbit 196 (t+1))) :
    PalStartsL [1,1,1,1,0,0] (orbit 196 (t+1)) ∨
    PalStartsL [1,1,1,1,0,1] (orbit 196 (t+1)) ∨
    PalStartsL [1,2,1,0,0,0] (orbit 196 (t+1)) := by
  have hL := source_width_six t L d hcan hpal
  let q := columnSum d L
  have hnorm : lowDigits (wordPrefix q 6) 0=wordPrefix (output q) 6 := by
    simpa only [wordPrefix,carry] using lowDigits_segment q 0 6
  have hp := remaining_three_six_prefixes t L d hcan hc hpal
  change wordPrefix q 6=[11,0,11,0,0,0] ∨
    wordPrefix q 6=[11,0,11,0,0,11] ∨
    wordPrefix q 6=[11,11,0,0,0,0] at hp
  rcases hp with hp | hp | hp
  · have hout : wordPrefix (output q) 6=[1,1,1,1,0,0] := by
      rw [←hnorm,hp]
      rfl
    exact Or.inl (DigitBoundary.pal_starts_of_low_output (orbit 196 t) d L [1,1,1,1,0,0]
      hcan hc hpal (by simpa using hL) hout)
  · have hout : wordPrefix (output q) 6=[1,1,1,1,0,1] := by
      rw [←hnorm,hp]
      rfl
    exact Or.inr (Or.inl
      (DigitBoundary.pal_starts_of_low_output (orbit 196 t) d L [1,1,1,1,0,1]
        hcan hc hpal (by simpa using hL) hout))
  · have hout : wordPrefix (output q) 6=[1,2,1,0,0,0] := by
      rw [←hnorm,hp]
      rfl
    exact Or.inr (Or.inr
      (DigitBoundary.pal_starts_of_low_output (orbit 196 t) d L [1,2,1,0,0,0]
        hcan hc hpal (by simpa using hL) hout))

#print axioms remaining_three_six_prefixes
#print axioms remaining_three_digit_prefixes
end Direct196Overflow.SixthBoundary
