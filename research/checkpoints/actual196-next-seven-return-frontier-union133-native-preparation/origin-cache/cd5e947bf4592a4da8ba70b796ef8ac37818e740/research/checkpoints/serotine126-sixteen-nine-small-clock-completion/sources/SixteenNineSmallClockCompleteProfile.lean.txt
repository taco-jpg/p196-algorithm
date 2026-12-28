import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile

/-!
The first endpoint discharges only the missing early-clock guard for a
canonical actual row with width at least five and outer coefficient sixteen.
Foundation already bounds the clock below by three; the exact clock-three
and clock-four canonical values exclude the two remaining cases.

The second endpoint applies the accepted five-predecessor public theorem
once to that same input row. Its complete conclusion is retained literally.
The last canonical row and the accepted numeric width bound further give
input clock at least ten. No predecessor classifier or scalar census is new.

The decimal-digit and canonical-outer transport helpers are literal reuse
from R126's source-reviewed finite-clock packet764c; that packet remains
native pending and is not imported. The actual dependencies are accepted
Foundation and accepted SixteenNineSmall only. Root95 suggested checking
the exact missing guard; R126 authored this focused completion.

This source is uncompiled. It proves no actual occurrence, closed
predecessor property, minimum-clock contradiction, or P196 conclusion.
-/

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables true

namespace P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile

private def decimal_digit (n i : Nat) : Nat := (n / 10^i) % 10

private theorem decimal_digit_le (n i : Nat) : decimal_digit n i ≤ 9 := by
  have hmod : (n / 10^i) % 10 < 10 := Nat.mod_lt _ (by decide)
  dsimp only [decimal_digit]
  omega

private theorem canonical_outer_eq
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hd : Canonical n d W) (he : Canonical n e L) :
    columnSum d W 0 = columnSum e L 0 := by
  have hwidth : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical n d W hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical n e L he)
  subst W
  have hvalue : value d L = value e L :=
    hd.2.2.2.trans he.2.2.2.symm
  have hdigits := DecimalDigits.value_injective d e L hd.2.1 he.2.1 hvalue
  have hL : 0 < L := hd.1
  have hfirst : d 0 = e 0 := hdigits 0 hL
  have hlast : d (L-1) = e (L-1) := hdigits (L-1) (by omega)
  simp only [columnSum, reflected, Nat.sub_zero, hfirst, hlast]

private theorem canonical_7436 :
    Canonical 7436 (decimal_digit 7436) 4 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _hi
  exact decimal_digit_le 7436 i

private theorem canonical_13783 :
    Canonical 13783 (decimal_digit 13783) 5 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _hi
  exact decimal_digit_le 13783 i

private theorem canonical_clock_width_upper
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) :
    2*W ≤ k+7 := by
  obtain ⟨e,L,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hwidth : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e L he)
  omega

theorem actual196_outer_sixteen_width_five_clock
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 16) : 5 ≤ k := by
  have hupper := canonical_clock_width_upper k W d hcanon
  have hk3 : 3 ≤ k := by omega
  by_cases hk5 : 5 ≤ k
  · exact hk5
  · have hcases : k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl
    · have h3 : orbit 196 3 = 7436 := Lychrel196.first_steps.2.2
      have hc : Canonical 7436 d W := by simpa only [h3] using hcanon
      have hwidth : W = 4 :=
        (DecimalQuantitativeMass.decimalLength_of_canonical 7436 d W hc).symm.trans
          (DecimalQuantitativeMass.decimalLength_of_canonical
            7436 (decimal_digit 7436) 4 canonical_7436)
      omega
    · have h3 : orbit 196 3 = 7436 := Lychrel196.first_steps.2.2
      have h4 : orbit 196 4 = 13783 := by
        change step (orbit 196 3) = 13783
        rw [h3]
        decide
      have hc : Canonical 13783 d W := by simpa only [h4] using hcanon
      have houter := canonical_outer_eq
        13783 d (decimal_digit 13783) W 5 hc canonical_13783
      have he : columnSum (decimal_digit 13783) 5 0 = 4 := by decide
      rw [he] at houter
      omega

theorem actual196_sixteen_nine_small_clock_complete_profile
    (k W u : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hu : u ≤ 7) (h0 : columnSum d W 0 = 16)
    (h1 : columnSum d W 1 = 9) (h2 : columnSum d W 2 = u) :
    10 ≤ k ∧ 7 ≤ W ∧ ∃ r s t v z : Nat → Nat, ∃ h : Nat, h ≤ 1 ∧
        Canonical (orbit 196 (k-1)) r W ∧
        Admissible W (columnSum r W) ∧
        carry (columnSum r W) W = 0 ∧
        nextWidth (columnSum r W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum r W) W i = columnSum d W i) ∧
        [(columnSum r W) 0,(columnSum r W) 1,(columnSum r W) 2] = [8,4,10+u/2] ∧
        [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,0,1] ∧
        [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,0,1,u%2] ∧
        Canonical (orbit 196 (k-2)) s W ∧
        Admissible W (columnSum s W) ∧
        carry (columnSum s W) W = 0 ∧
        nextWidth (columnSum s W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum s W) W i = columnSum r W i) ∧
        [(columnSum s W) 0,(columnSum s W) 1,(columnSum s W) 2] = [4,2,5+u/4] ∧
        [carry (columnSum s W) 0,carry (columnSum s W) 1,carry (columnSum s W) 2,carry (columnSum s W) 3] = [0,0,0,0] ∧
        [carry (columnSum s W) W,carry (columnSum s W) (W-1),carry (columnSum s W) (W-2),carry (columnSum s W) (W-3)] = [0,0,0,(u/2)%2] ∧
        Canonical (orbit 196 (k-3)) t W ∧
        Admissible W (columnSum t W) ∧
        carry (columnSum t W) W = 0 ∧
        nextWidth (columnSum t W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum t W) W i = columnSum s W i) ∧
        [(columnSum t W) 0,(columnSum t W) 1,(columnSum t W) 2] = [2,1,2+u/4] ∧
        [carry (columnSum t W) 0,carry (columnSum t W) 1,carry (columnSum t W) 2,carry (columnSum t W) 3] = [0,0,0,0] ∧
        [carry (columnSum t W) W,carry (columnSum t W) (W-1),carry (columnSum t W) (W-2),carry (columnSum t W) (W-3)] = [0,0,0,1-u/4] ∧
        Canonical (orbit 196 (k-4)) v W ∧
        Admissible W (columnSum v W) ∧
        carry (columnSum v W) W = 0 ∧
        nextWidth (columnSum v W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum v W) W i = columnSum t W i) ∧
        [(columnSum v W) 0,(columnSum v W) 1,(columnSum v W) 2] = [1,0,11] ∧
        [carry (columnSum v W) 0,carry (columnSum v W) 1,carry (columnSum v W) 2,carry (columnSum v W) 3] = [0,0,0,1] ∧
        [carry (columnSum v W) W,carry (columnSum v W) (W-1),carry (columnSum v W) (W-2),carry (columnSum v W) (W-3)] = [0,0,1,u/4] ∧
        Canonical (orbit 196 (k-5)) z (W-1) ∧
        Admissible (W-1) (columnSum z (W-1)) ∧
        carry (columnSum z (W-1)) (W-1) = 1 ∧
        nextWidth (columnSum z (W-1)) (W-1) = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum z (W-1)) (W-1) i = columnSum v W i) ∧
        [(columnSum z (W-1)) 0,(columnSum z (W-1)) 1,(columnSum z (W-1)) 2] = [10,9,1] ∧
        [carry (columnSum z (W-1)) 0,carry (columnSum z (W-1)) 1,carry (columnSum z (W-1)) 2,carry (columnSum z (W-1)) 3] = [0,1,1,0] ∧
        [carry (columnSum z (W-1)) (W-1),carry (columnSum z (W-1)) ((W-1)-1),carry (columnSum z (W-1)) ((W-1)-2),carry (columnSum z (W-1)) ((W-1)-3)] = [1,0,0,h] := by
  have hk5 : 5 ≤ k :=
    actual196_outer_sixteen_width_five_clock k W d hcanon hW h0
  have hprofile :=
    SixteenNineSmallFivePredecessorProfile.actual196_sixteen_nine_small_five_predecessor_profile
      k W u d hk5 hcanon (by omega) hu h0 h1 h2
  have hk10 : 10 ≤ k := by
    obtain ⟨hW7,_r,_s,_t,_v,z,_h,_hh,hrows⟩ := hprofile
    -- Each of the first four retained row records has eight conjuncts.
    rcases hrows with ⟨_,_,_,_,_,_,_,_,
      _,_,_,_,_,_,_,_,
      _,_,_,_,_,_,_,_,
      _,_,_,_,_,_,_,_,
      hcanZ,_⟩
    have hlastWidth := canonical_clock_width_upper (k-5) (W-1) z hcanZ
    omega
  exact ⟨hk10,hprofile⟩

#print axioms P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile.actual196_outer_sixteen_width_five_clock
#print axioms P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile.actual196_sixteen_nine_small_clock_complete_profile

end P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile
