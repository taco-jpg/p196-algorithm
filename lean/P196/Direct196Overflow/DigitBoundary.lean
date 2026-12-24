import P196.Direct196Overflow.Boundary
import P196.Agent117P2641.Agent124PrefixL

/-! The two surviving actual196 source-column alternatives, expressed as
leading decimal digits of the actual palindromic successor. The leading
prefix is obtained from the canonical overflowing output and full palindrome
reflection; a locally palindromic prefix would not justify this conclusion. -/

namespace Direct196Overflow.DigitBoundary

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Agent124.PrefixK Agent124.PrefixL

theorem pal_starts_of_low_output (n : Nat) (d : Nat → Nat)
    (L : Nat) (pre : List Nat)
    (hcan : Canonical n d L)
    (hc : carry (columnSum d L) L = 1)
    (hpal : Palindrome (step n))
    (hlen : pre.length ≤ L)
    (hprefix : wordPrefix (output (columnSum d L)) pre.length = pre) :
    PalStartsL pre (step n) := by
  let q := columnSum d L
  let e := extended q L
  have hnext : Canonical (step n) e (L + 1) :=
    canonical_next_overflow n d L hcan hc
  have hpvalue : Palindrome (value e (L + 1)) := by
    rw [hnext.2.2.2]
    exact hpal
  have hsym := (palindrome_value_iff e (L + 1) hnext.2.1
    (Or.inr hnext.2.2.1)).mp hpvalue
  change wordPrefix (output q) pre.length = pre at hprefix
  rw [wordPrefix_eq_range_map] at hprefix
  refine ⟨hpal, e, L + 1, hnext, by omega, ?_⟩
  intro i hi
  have hiL : i < L := by omega
  calc
    e (L + 1 - 1 - i) = e i := (hsym i (by omega)).symm
    _ = output q i := by simp only [e, extended, if_pos hiL]
    _ = ((List.range pre.length).map (output q)).getD i 0 :=
      (getD_range_map (output q) pre.length i hi).symm
    _ = pre.getD i 0 := congrArg (fun w : List Nat => w.getD i 0) hprefix

/-- A hypothetical actual196 palindromic successor with an actual final
carry of one must begin with1111 or1210. These are necessary alternatives;
neither an occurrence nor a first-palindrome assertion is introduced. -/
theorem remaining_two_digit_prefixes (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    PalStartsL [1,1,1,1] (orbit 196 (t + 1)) ∨
    PalStartsL [1,2,1,0] (orbit 196 (t + 1)) := by
  have ht : ¬ t + 1 ≤ 100 := fun ht =>
    no_palindrome_through_100 (t + 1) ht hpal
  obtain ⟨e, W, he, hlow, _⟩ := numeric196_width_bounds t
  have hLW : L = W := (canonical_unique hcan he).1
  have hL : 4 ≤ L := by omega
  let q := columnSum d L
  have hnorm : lowDigits (wordPrefix q 4) 0 = wordPrefix (output q) 4 := by
    simpa only [wordPrefix, carry] using lowDigits_segment q 0 4
  have hp := Boundary.remaining_two_four_prefixes t L d hcan hc hpal
  change wordPrefix q 4 = [11,0,11,0] ∨
    wordPrefix q 4 = [11,11,0,0] at hp
  rcases hp with hp | hp
  · have hout : wordPrefix (output q) 4 = [1,1,1,1] := by
      rw [← hnorm, hp]
      rfl
    exact Or.inl (pal_starts_of_low_output (orbit 196 t) d L [1,1,1,1]
      hcan hc hpal (by simpa using hL) hout)
  · have hout : wordPrefix (output q) 4 = [1,2,1,0] := by
      rw [← hnorm, hp]
      rfl
    exact Or.inr (pal_starts_of_low_output (orbit 196 t) d L [1,2,1,0]
      hcan hc hpal (by simpa using hL) hout)

#print axioms pal_starts_of_low_output
#print axioms remaining_two_digit_prefixes

end Direct196Overflow.DigitBoundary
