import P196.Direct196Overflow.SixthBoundary
import P196.Direct196Overflow.Prefix101001Seventh
import P196.Direct196Overflow.DigitBoundary

/-! Necessary seven-column and leading-digit alternatives for an actual196
overflowing palindromic successor. The three newly certified exclusions are
consumed at their actual ordinary time. Both unresolved 110000 extensions
remain explicit alternatives. -/
namespace Direct196Overflow.SeventhBoundary
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Agent124.PrefixK Agent124.PrefixL

private theorem source_width_seven (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hpal : Palindrome (orbit 196 (t+1))) : 7≤L := by
  have ht : ¬t+1≤100 := fun ht => no_palindrome_through_100 (t+1) ht hpal
  obtain ⟨e,W,he,hlow,_⟩ := numeric196_width_bounds t
  have hLW : L=W := (canonical_unique hcan he).1
  omega

/-- Necessary seven-column alternatives for an actual196 overflowing
palindromic successor. Neither unresolved 110000 extension is excluded. -/
theorem remaining_three_seven_prefixes (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (orbit 196 (t+1))) :
    wordPrefix (columnSum d L) 7=[11,0,11,0,0,0,0] ∨
    wordPrefix (columnSum d L) 7=[11,11,0,0,0,0,0] ∨
    wordPrefix (columnSum d L) 7=[11,11,0,0,0,0,11] := by
  have hL := source_width_seven t L d hcan hpal
  let q := columnSum d L
  change wordPrefix q 7=[11,0,11,0,0,0,0] ∨
    wordPrefix q 7=[11,11,0,0,0,0,0] ∨
    wordPrefix q 7=[11,11,0,0,0,0,11]
  have hpvalue : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  obtain ⟨_,hall⟩ := (step_palindrome_iff_overflow d L hcan.1
    hcan.2.1 hcan.2.2.1 hc).mp hpvalue
  have hcell6 : q 6=0 ∨ q 6=11 := hall 6 (by omega)
  have hstart := SixthBoundary.remaining_three_six_prefixes t L d hcan hc hpal
  change wordPrefix q 6=[11,0,11,0,0,0] ∨
    wordPrefix q 6=[11,0,11,0,0,11] ∨
    wordPrefix q 6=[11,11,0,0,0,0] at hstart
  rcases hstart with hstart | hstart | hstart
  · have hv : q 0=11 ∧ q 1=0 ∧ q 2=11 ∧ q 3=0 ∧ q 4=0 ∧ q 5=0 := by
      simpa [wordPrefix,segment] using hstart
    rcases hv with ⟨h0,h1,h2,h3,h4,h5⟩
    rcases hcell6 with h6 | h6
    · exact Or.inl (by simp [wordPrefix,segment,h0,h1,h2,h3,h4,h5,h6])
    · apply False.elim
      apply Prefix101001Seventh.no_196_palindrome_after_prefix t d L
        ⟨0,by decide⟩ hcan hpal
      rw [projectK_long _ _ _ hL]
      change wordPrefix q 7=[11,0,11,0,0,0,11]
      simp [wordPrefix,segment,h0,h1,h2,h3,h4,h5,h6]
  · have hv : q 0=11 ∧ q 1=0 ∧ q 2=11 ∧ q 3=0 ∧ q 4=0 ∧ q 5=11 := by
      simpa [wordPrefix,segment] using hstart
    rcases hv with ⟨h0,h1,h2,h3,h4,h5⟩
    rcases hcell6 with h6 | h6
    · apply False.elim
      apply Prefix101001Seventh.no_196_palindrome_after_prefix t d L
        ⟨1,by decide⟩ hcan hpal
      rw [projectK_long _ _ _ hL]
      change wordPrefix q 7=[11,0,11,0,0,11,0]
      simp [wordPrefix,segment,h0,h1,h2,h3,h4,h5,h6]
    · apply False.elim
      apply Prefix101001Seventh.no_196_palindrome_after_prefix t d L
        ⟨2,by decide⟩ hcan hpal
      rw [projectK_long _ _ _ hL]
      change wordPrefix q 7=[11,0,11,0,0,11,11]
      simp [wordPrefix,segment,h0,h1,h2,h3,h4,h5,h6]
  · have hv : q 0=11 ∧ q 1=11 ∧ q 2=0 ∧ q 3=0 ∧ q 4=0 ∧ q 5=0 := by
      simpa [wordPrefix,segment] using hstart
    rcases hv with ⟨h0,h1,h2,h3,h4,h5⟩
    rcases hcell6 with h6 | h6
    · exact Or.inr (Or.inl
        (by simp [wordPrefix,segment,h0,h1,h2,h3,h4,h5,h6]))
    · exact Or.inr (Or.inr
        (by simp [wordPrefix,segment,h0,h1,h2,h3,h4,h5,h6]))

/-- Leading decimal prefixes of the same actual palindromic successor.
The full-palindrome reflection helper is reused without a local symmetry
substitute. No occurrence or first-palindrome claim is introduced. -/
theorem remaining_three_digit_prefixes (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (orbit 196 (t+1))) :
    PalStartsL [1,1,1,1,0,0,0] (orbit 196 (t+1)) ∨
    PalStartsL [1,2,1,0,0,0,0] (orbit 196 (t+1)) ∨
    PalStartsL [1,2,1,0,0,0,1] (orbit 196 (t+1)) := by
  have hL := source_width_seven t L d hcan hpal
  let q := columnSum d L
  have hnorm : lowDigits (wordPrefix q 7) 0=wordPrefix (output q) 7 := by
    simpa only [wordPrefix,carry] using lowDigits_segment q 0 7
  have hp := remaining_three_seven_prefixes t L d hcan hc hpal
  change wordPrefix q 7=[11,0,11,0,0,0,0] ∨
    wordPrefix q 7=[11,11,0,0,0,0,0] ∨
    wordPrefix q 7=[11,11,0,0,0,0,11] at hp
  rcases hp with hp | hp | hp
  · have hout : wordPrefix (output q) 7=[1,1,1,1,0,0,0] := by
      rw [←hnorm,hp]
      rfl
    exact Or.inl (DigitBoundary.pal_starts_of_low_output (orbit 196 t) d L
      [1,1,1,1,0,0,0] hcan hc hpal (by simpa using hL) hout)
  · have hout : wordPrefix (output q) 7=[1,2,1,0,0,0,0] := by
      rw [←hnorm,hp]
      rfl
    exact Or.inr (Or.inl (DigitBoundary.pal_starts_of_low_output (orbit 196 t) d L
      [1,2,1,0,0,0,0] hcan hc hpal (by simpa using hL) hout))
  · have hout : wordPrefix (output q) 7=[1,2,1,0,0,0,1] := by
      rw [←hnorm,hp]
      rfl
    exact Or.inr (Or.inr (DigitBoundary.pal_starts_of_low_output (orbit 196 t) d L
      [1,2,1,0,0,0,1] hcan hc hpal (by simpa using hL) hout))

#print axioms remaining_three_seven_prefixes
#print axioms remaining_three_digit_prefixes
end Direct196Overflow.SeventhBoundary

