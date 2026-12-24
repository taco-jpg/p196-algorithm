import P196.Direct196Overflow.AZeroPositiveResidueControl

/-!
The exact positive-control seed has no ordinary reverse-and-add predecessor.
This keeps its individual target digits, not merely their paired sums.
Only eight literal target digits are checked; the contradiction then uses
the existing canonical-output, symmetry, and binary-carry theorems.
No claim is made about other representatives of the same paired profile.
-/
namespace Direct196Overflow.AZeroPositiveResiduePredecessor
open Lychrel196 DecimalDigits FoldedDecimal
open AZeroPositiveResidueControl
set_option autoImplicit false
set_option Elab.async false

private theorem seed_boundary_digits :
    rowDigits 0 0 = 8 ∧ rowDigits 0 1 = 4 ∧
    rowDigits 0 2 = 4 ∧ rowDigits 0 3 = 4 ∧
    rowDigits 0 24 = 8 ∧ rowDigits 0 23 = 5 ∧
    rowDigits 0 22 = 5 ∧ rowDigits 0 21 = 5 := by
  decide +kernel

private theorem four_pair_scalar
    (a0 a1 a2 a3 c1 c2 c3 c4 r1 r2 r3 r4 : Nat)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1)
    (hr1 : r1 ≤ 1) (hr2 : r2 ≤ 1) (hr3 : r3 ≤ 1) (hr4 : r4 ≤ 1)
    (h0 : 8 + 10 * c1 = a0) (hb0 : 8 = a0 + r1)
    (h1 : 4 + 10 * c2 = a1 + c1) (hb1 : 5 + 10 * r1 = a1 + r2)
    (h2 : 4 + 10 * c3 = a2 + c2) (hb2 : 5 + 10 * r2 = a2 + r3)
    (h3 : 4 + 10 * c4 = a3 + c3) (hb3 : 5 + 10 * r3 = a3 + r4) :
    False := by
  omega

private theorem four_output_pairs_impossible (q : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L)
    (hq : ∀ i, i < L → q i ≤ 18)
    (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : DecimalDigits.carry q L = 0)
    (hlow : output q 0 = 8 ∧ output q 1 = 4 ∧
      output q 2 = 4 ∧ output q 3 = 4)
    (hhigh : output q (L - 1) = 8 ∧ output q (L - 1 - 1) = 5 ∧
      output q (L - 1 - 2) = 5 ∧ output q (L - 1 - 3) = 5) :
    False := by
  obtain ⟨hl0,hl1,hl2,hl3⟩ := hlow
  obtain ⟨hh0,hh1,hh2,hh3⟩ := hhigh
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hr0 : DecimalZeroGap.backCarry q L 0 = 0 := by
    simpa only [DecimalZeroGap.backCarry,Nat.sub_zero] using hc
  have ho0 : DecimalZeroGap.backOutput q L 0 = 8 := by
    simpa only [DecimalZeroGap.backOutput,Nat.sub_zero] using hh0
  have ho1 : DecimalZeroGap.backOutput q L 1 = 5 := hh1
  have ho2 : DecimalZeroGap.backOutput q L 2 = 5 := hh2
  have ho3 : DecimalZeroGap.backOutput q L 3 = 5 := hh3
  have hf0 := column_equation q 0
  have hf1 := column_equation q 1
  have hf2 := column_equation q 2
  have hf3 := column_equation q 3
  have hb0 := DecimalZeroGap.back_column_equation q L 0 hs (by omega)
  have hb1 := DecimalZeroGap.back_column_equation q L 1 hs (by omega)
  have hb2 := DecimalZeroGap.back_column_equation q L 2 hs (by omega)
  have hb3 := DecimalZeroGap.back_column_equation q L 3 hs (by omega)
  rw [hl0,hc0,Nat.add_zero] at hf0
  rw [hl1] at hf1
  rw [hl2] at hf2
  rw [hl3] at hf3
  rw [ho0,hr0,Nat.mul_zero,Nat.add_zero] at hb0
  rw [ho1] at hb1
  rw [ho2] at hb2
  rw [ho3] at hb3
  exact four_pair_scalar (q 0) (q 1) (q 2) (q 3)
    (DecimalDigits.carry q 1) (DecimalDigits.carry q 2)
    (DecimalDigits.carry q 3) (DecimalDigits.carry q 4)
    (DecimalZeroGap.backCarry q L 1) (DecimalZeroGap.backCarry q L 2)
    (DecimalZeroGap.backCarry q L 3) (DecimalZeroGap.backCarry q L 4)
    (carry_bounded q L hq 1 (by omega))
    (carry_bounded q L hq 2 (by omega))
    (carry_bounded q L hq 3 (by omega))
    (carry_bounded q L hq 4 (by omega))
    (DecimalZeroGap.backCarry_bounded q L 1 hq)
    (DecimalZeroGap.backCarry_bounded q L 2 hq)
    (DecimalZeroGap.backCarry_bounded q L 3 hq)
    (DecimalZeroGap.backCarry_bounded q L 4 hq)
    hf0 hb0 hf1 hb1 hf2 hb2 hf3 hb3

/-- The exact seed is not an ordinary image; its paired profile is not excluded. -/
theorem no_ordinary_predecessor (n : Nat) :
    Lychrel196.step n ≠ AZeroPositiveResidueControl.seed := by
  intro hstep
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := by omega
    subst n
    change 0 = seed at hstep
    have hpos := ordinary_trace.1
    omega
  obtain ⟨d,L,hcan⟩ := DecimalDigits.canonical_exists n hn
  have hseed : Canonical seed (rowDigits 0) 25 := canonical_rows ⟨0,by decide⟩
  obtain ⟨hl0,hl1,hl2,hl3,hh0,hh1,hh2,hh3⟩ := seed_boundary_digits
  rcases actual_overflow_cases d L hcan.2.1 with hc | hc
  · have hnext := canonical_next_no_overflow n d L hcan hc
    rw [hstep] at hnext
    obtain ⟨hW,hdigits⟩ :=
      SevenColumnKernel.PalindromeBridge.canonical_unique hnext hseed
    subst L
    have hout : ∀ i, i < 25 →
        output (columnSum d 25) i = rowDigits 0 i := hdigits
    have hlow :
        output (columnSum d 25) 0 = 8 ∧ output (columnSum d 25) 1 = 4 ∧
        output (columnSum d 25) 2 = 4 ∧ output (columnSum d 25) 3 = 4 :=
      ⟨(hout 0 (by decide)).trans hl0,(hout 1 (by decide)).trans hl1,
        (hout 2 (by decide)).trans hl2,(hout 3 (by decide)).trans hl3⟩
    have hhigh :
        output (columnSum d 25) (25 - 1) = 8 ∧
        output (columnSum d 25) (25 - 1 - 1) = 5 ∧
        output (columnSum d 25) (25 - 1 - 2) = 5 ∧
        output (columnSum d 25) (25 - 1 - 3) = 5 :=
      ⟨(hout 24 (by decide)).trans hh0,(hout 23 (by decide)).trans hh1,
        (hout 22 (by decide)).trans hh2,(hout 21 (by decide)).trans hh3⟩
    exact four_output_pairs_impossible (columnSum d 25) 25 (by decide)
      (columnSum_bounded d 25 hcan.2.1)
      (fun i hi => columnSum_symmetric d 25 i hi) hc hlow hhigh
  · have hnext := canonical_next_overflow n d L hcan hc
    rw [hstep] at hnext
    obtain ⟨hW,hdigits⟩ :=
      SevenColumnKernel.PalindromeBridge.canonical_unique hnext hseed
    have hL : L = 24 := by omega
    subst L
    have he : extended (columnSum d 24) 24 24 = rowDigits 0 24 :=
      hdigits 24 (by decide)
    rw [hh0] at he
    have himpossible : (1 : Nat) = 8 := by
      simpa only [extended,Nat.lt_irrefl,if_false,hc] using he
    omega

#print axioms no_ordinary_predecessor
end Direct196Overflow.AZeroPositiveResiduePredecessor
