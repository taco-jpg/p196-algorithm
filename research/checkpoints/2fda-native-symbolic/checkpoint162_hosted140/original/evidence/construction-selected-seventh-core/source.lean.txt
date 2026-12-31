import Lean
import P196.Actual196SixThirteenNineSevenSelectedSeventh
import P196.Actual196NineOneThirteenTwelveFourSixObstruction
import P196.Actual196SixThirteenFourSevenObstruction

/-!
Actual predecessor attachment for the retained selected head-eighteen arm.
The canonical predecessor and all forward equations stay on the same word.
The existing four-six obstruction removes only its exact alternative.
The later original-history tuple and its other alternatives are retained.
-/
namespace Actual196FirstGrowingFifteenSelectedSeventhAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196NineOneThirteenTwelveFourSixObstruction
open Actual196SixThirteenNineSevenSelectedSeventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "selectedAncestorSeventh%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenNineSevenSelectedSeventh
    (`Actual196SixThirteenNineSevenSelectedSeventh ++ n.getId)))

private theorem eighteen_zero_zero
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 18=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=9 ∧ z=0 ∧ SevenColumn.carry A 0=0 := by
  have hsum : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have h0 : SevenColumn.lowDigit A 0=A := by
    exact Nat.mod_eq_of_lt (by omega)
  have hzv : SevenColumn.lowDigit A z=A+z := Nat.mod_eq_of_lt hsum
  rw [h0,hzv] at he
  have hA9 : A=9 := by omega
  have hz0 : z=0 := by omega
  exact ⟨hA9,hz0,by rw [hA9]; all_goals decide +kernel⟩

private theorem nine_lower_one_reverse_zero
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 9=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    (A=4 ∧ z=0 ∧ SevenColumn.carry A 1=0) ∨
    (A=9 ∧ z=0 ∧ SevenColumn.carry A 1=1) := by
  have _hz_preserved := hz
  have hsum : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hm : SevenColumn.lowDigit A z=A+z := Nat.mod_eq_of_lt hsum
  rw [hm] at he
  by_cases hA9 : A=9
  · have hz0 : z=0 := by omega
    exact Or.inr ⟨hA9,hz0,by rw [hA9]; all_goals decide +kernel⟩
  · have hA8 : A≤8 := by omega
    have hlow : SevenColumn.lowDigit A 1=A+1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hlow] at he
    have hA4 : A=4 := by omega
    have hz0 : z=0 := by omega
    exact Or.inl ⟨hA4,hz0,by rw [hA4]; all_goals decide +kernel⟩

private theorem head_seventh_source
    (n A z : Nat) (hn : n<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 2+9*n=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=11+4*n ∧ z=n ∧ SevenColumn.carry A 0=1 := by
  have hnc : n=0 ∨ n=1 := by omega
  rcases hnc with rfl|rfl
  · simpa using nongrowing_inverse_unique 2 A 0 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he
  · simpa using nongrowing_inverse_unique 11 A 0 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he

private theorem selected_head_nongrowing_seven
    (n : Nat) (hn : n<2) (s : List Nat)
    (h : NoOverflow [18,3,7,5,9,12,2+9*n] s 0 0) :
    (∃ rest, s=9::1::13::12::4::6::rest) ∨
      s=[9,1,13,12,9,5,11+4*n] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 := eighteen_zero_zero A0 z0 hA0 hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=1 ∧ z1=1 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 3 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=13 ∧ z2=1 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 7 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=12 ∧ z3=0 ∧ SevenColumn.carry A3 1=1 := by
    simpa using nongrowing_inverse_unique 5 A3 1 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  rcases nine_lower_one_reverse_zero A4 z4 hA4 hz4 hy4 he4 with h4 | h4
  · rw [h4.2.2,h4.2.1] at tail4
    obtain ⟨A5,z5,s6,hs5,hA5,hz5,hy5,he5,_tail5⟩ := nongrowing_uncons tail4
    have h5 : A5=6 ∧ z5=0 ∧ SevenColumn.carry A5 0=0 := by
      simpa using nongrowing_inverse_unique 12 A5 0 0 z5
        (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
    exact Or.inl ⟨s6,by rw [hs0,hs1,hs2,hs3,hs4,hs5,
      h0.1,h1.1,h2.1,h3.1,h4.1,h5.1]⟩
  · rw [h4.2.2,h4.2.1] at tail4
    obtain ⟨A5,z5,s6,hs5,hA5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
    have h5 : A5=5 ∧ z5=1 ∧ SevenColumn.carry A5 1=0 := by
      simpa using nongrowing_inverse_unique 12 A5 1 0 z5
        (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
    rw [h5.2.2,h5.2.1] at tail5
    obtain ⟨A6,z6,_s7,hs6,hA6,hz6,hy6,he6,tail6⟩ := nongrowing_uncons tail5
    have h6 := head_seventh_source n A6 z6 hn hA6 hz6 hy6 he6
    cases tail6
    exact Or.inr (by rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,
      h0.1,h1.1,h2.1,h3.1,h4.1,h5.1,h6.1])

private theorem nine_one_six_prefix_width
    (K : Nat) (q : Nat → Nat) (ha : Admissible K q)
    (hK : 6≤K) (hp : wordPrefix q 6=[9,1,13,12,9,5]) : 12≤K := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  change q 0=9 at h0
  change q 1=1 at h1
  change q 2=13 at h2
  change q 3=12 at h3
  change q 4=9 at h4
  change q 5=5 at h5
  by_cases hw : 12≤K
  · exact hw
  · have hc : K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 ∨ K=11 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
    · have hs := ha.2.2.2.1 0 (by decide)
      have he : q 0=q 5 := hs
      omega
    · have hs := ha.2.2.2.1 1 (by decide)
      have he : q 1=q 5 := hs
      omega
    · have hs := ha.2.2.2.1 2 (by decide)
      have he : q 2=q 5 := hs
      omega
    · have hs := ha.2.2.2.1 3 (by decide)
      have he : q 3=q 5 := hs
      omega
    · have hs := ha.2.2.2.1 4 (by decide)
      have he : q 4=q 5 := hs
      omega
    · have he := ha.2.2.2.2 5 (by decide) (by decide)
      rw [h5] at he
      omega

private theorem actual_selected_head_eighteen_predecessor
    (t L n : Nat) (d : Nat → Nat) (hL : 7≤L) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[18,3,7,5,9,12,2+9*n]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 12≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 7=[9,1,13,12,9,5,11+4*n] ∧ t-1<t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  change columnSum d L 0=18 at h0
  have hc0 : nextColumns q K 0=columnSum d L 0 := hcols 0 (by omega)
  have hout : nextColumns q K 0=18 := hc0.trans h0
  have ho : DecimalDigits.carry q K=0 :=
    forward_head_gt_ten_nongrowing q K ha (by rw [hout]; all_goals decide +kernel)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hip := ((selectedAncestorSeventh% image_seven) q K L d hL hcols).trans hp
  have hno := nongrowing_prefix q K 7 [18,3,7,5,9,12,2+9*n]
    ha (by omega) ho hip
  rcases selected_head_nongrowing_seven n hn (wordPrefix q 7) hno with hbad | hs
  · obtain ⟨rest,hbad⟩ := hbad
    have hp6 := congrArg (fun xs : List Nat => xs.take 6) hbad
    change wordPrefix q 6=[9,1,13,12,4,6] at hp6
    exact False.elim (actual_nine_one_thirteen_twelve_four_six_impossible
      (t-1) K e (by omega) he hp6)
  · have hp6 := congrArg (fun xs : List Nat => xs.take 6) hs
    change wordPrefix q 6=[9,1,13,12,9,5] at hp6
    have hK12 := nine_one_six_prefix_width K q ha (by omega) hp6
    exact ⟨e,K,he,hKL,hK12,hw,hcols,ho,hs,by omega⟩

macro "selectedAncestorSixThirteen%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenNineSevenRefinement
    (`Actual196SixThirteenNineSevenRefinement ++ n.getId)))

private theorem nine_zero_zero
    (A z : Nat) (_hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 9=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=4 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
  have hsum : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have h0 : SevenColumn.lowDigit A 0=A := Nat.mod_eq_of_lt (by omega)
  have hzv : SevenColumn.lowDigit A z=A+z := Nat.mod_eq_of_lt hsum
  rw [h0,hzv] at he
  have hA4 : A=4 := by omega
  have hz1 : z=1 := by omega
  exact ⟨hA4,hz1,by rw [hA4]; all_goals decide +kernel⟩

private theorem next_seventh_source
    (n b A z : Nat) (hn : n<2) (hb : b<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=b)
    (he : 11+4*n=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=5+2*n+10*b ∧ z=0 ∧ SevenColumn.carry A 1=b := by
  have hnc : n=0 ∨ n=1 := by omega
  have hbc : b=0 ∨ b=1 := by omega
  rcases hnc with rfl|rfl <;> rcases hbc with rfl|rfl
  · simpa using nongrowing_inverse_unique 11 A 1 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he
  · simpa using nongrowing_inverse_unique 11 A 1 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he
  · simpa using nongrowing_inverse_unique 15 A 1 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he
  · simpa using nongrowing_inverse_unique 15 A 1 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he

private theorem nine_one_nongrowing_seven
    (n : Nat) (hn : n<2) (s : List Nat)
    (h : NoOverflow [9,1,13,12,9,5,11+4*n] s 0 0) :
    s=[4,10,16,5,9,12,15+2*n] ∨ s=[4,10,16,5,14,12,5+2*n] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 := nine_zero_zero A0 z0 hA0 hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=10 ∧ z1=1 ∧ SevenColumn.carry A1 0=1 := by
    simpa using nongrowing_inverse_unique 1 A1 0 1 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=16 ∧ z2=0 ∧ SevenColumn.carry A2 1=1 := by
    simpa using nongrowing_inverse_unique 13 A2 1 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=5 ∧ z3=1 ∧ SevenColumn.carry A3 1=0 := by
    simpa using nongrowing_inverse_unique 12 A3 1 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  rcases (selectedAncestorSixThirteen% nine_low_zero_high_one)
    A4 z4 hA4 hz4 hy4 he4 with h4large | h4nine
  · rw [h4large.2.2,h4large.2.1] at tail4
    obtain ⟨A5,z5,s6,hs5,hA5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
    have h5 : A5=12 ∧ z5=0 ∧ SevenColumn.carry A5 1=1 := by
      simpa using nongrowing_inverse_unique 5 A5 1 1 z5
        (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
    rw [h5.2.2,h5.2.1] at tail5
    obtain ⟨A6,z6,_s7,hs6,hA6,hz6,hy6,he6,tail6⟩ := nongrowing_uncons tail5
    have h6 := next_seventh_source n 0 A6 z6 hn (by decide) hA6 hz6 hy6 he6
    have hA6eq : A6=5+2*n := by simpa using h6.1
    cases tail6
    exact Or.inr (by rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,
      h0.1,h1.1,h2.1,h3.1,h4large.1,h5.1,hA6eq])
  · rw [h4nine.2.2,h4nine.2.1] at tail4
    obtain ⟨A5,z5,s6,hs5,hA5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
    have h5 : A5=12 ∧ z5=1 ∧ SevenColumn.carry A5 0=1 := by
      simpa using nongrowing_inverse_unique 5 A5 0 1 z5
        (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
    rw [h5.2.2,h5.2.1] at tail5
    obtain ⟨A6,z6,_s7,hs6,hA6,hz6,hy6,he6,tail6⟩ := nongrowing_uncons tail5
    have h6 := next_seventh_source n 1 A6 z6 hn (by decide) hA6 hz6 hy6 he6
    have hA6eq : A6=15+2*n := by omega
    cases tail6
    exact Or.inl (by rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,
      h0.1,h1.1,h2.1,h3.1,h4nine.1,h5.1,hA6eq])

private theorem nine_one_growing_first_false
    (p s : List Nat) (h : OverflowTail (1::p) s 18 1 1) : False := by
  obtain ⟨A,z,_tail,_hs,_hA,hz,hy,he,_rest⟩ := overflow_uncons h
  have hb := (growing_output_bounds 9 1 1 A z (by decide) hz hy he).1
  omega

private theorem actual_nine_one_selected_seventh_predecessor
    (t L n : Nat) (d : Nat → Nat) (hL : 12≤L) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[9,1,13,12,9,5,11+4*n]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 12≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      (wordPrefix (columnSum e K) 7=[4,10,16,5,9,12,15+2*n] ∨
       wordPrefix (columnSum e K) 7=[4,10,16,5,14,12,5+2*n]) ∧ t-1<t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hip := ((selectedAncestorSeventh% image_seven) q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 9 [1,13,12,9,5,11+4*n]
    (by decide) (by decide)
    (nine_one_growing_first_false [13,12,9,5,11+4*n])
    q K ha (by change 7≤K; omega) hip
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 7 [9,1,13,12,9,5,11+4*n]
    ha (by omega) ho hip
  have hsource := nine_one_nongrowing_seven n hn (wordPrefix q 7) hno
  exact ⟨e,K,he,hKL,by omega,hw,hcols,ho,hsource,by omega⟩

macro "selectedAncestorFourSix%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196NineOneThirteenTwelveFourSixObstruction
    (`Actual196NineOneThirteenTwelveFourSixObstruction ++ n.getId)))

private theorem four_ten_sixteen_five_nongrowing_four
    (s : List Nat) (h : NoOverflow [4,10,16,5] s 0 0) :
    s=[2,5,8,2] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=2 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 4 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=5 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 10 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=8 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 16 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,_s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=2 ∧ z3=1 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 5 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1,h3.1]

private theorem actual_four_ten_sixteen_five_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,10,16,5]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ t-1<t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hip7 := (selectedAncestorSeventh% image_seven) q K L d (by omega) hcols
  have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip7
  change wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 at hip4
  rw [hp] at hip4
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [4,10,16,5] ha (by omega) ho hip4
    have hsource := four_ten_sixteen_five_nongrowing_four (wordPrefix q 4) hno
    exact False.elim (actual_two_five_eight_two_impossible
      (t-1) K e (by omega) he hsource)
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,ho1] using hw
    exact ⟨e,K,he,hKL,by omega,hw,hcols,ho1,by omega⟩

private theorem four_ten_growing_seven_tail
    (A B C K : Nat) (q : Nat → Nat)
    (ha : Admissible K q) (hK : 7≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 7=[4,10,16,5,A,B,C]) :
    OverflowTail [10,16,5,A,B,C] (segment q 1 6) 13 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[4,10,16,5] at hp4
  have hhead : q 0=13 := (growing_four_frame 4 10 16 5
    (by decide) (by decide) q K ha (by omega) ho hp4).1
  have ht := actual_overflowTail q K 1 6 ha (by decide) hK ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at ht
  change OverflowTail (segment (nextColumns q K) 1 6) (segment q 1 6)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at ht
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 6=[10,16,5,A,B,C] at hrest
  have hlow : SevenColumn.carry 13 0=1 := by decide
  rw [hrest,hhead,hlow] at ht
  exact ht

private theorem four_ten_growing_three_source
    (A B C : Nat) (s : List Nat)
    (h : OverflowTail [10,16,5,A,B,C] s 13 1 1) :
    ∃ rest, s=6::9::15::rest ∧ OverflowTail [A,B,C] rest 15 1 1 := by
  obtain ⟨A0,p,s1,hs0,hA0,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨A1,q,s2,hs1,hA1,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 4 6 1 A0 p q
    (by decide) (by decide) (by decide) hA0 hp hq hy0 he0 hy1
  rw [h0.2,h0.1] at he1
  rw [h0.1] at hy1
  rw [h0.2] at tail1
  obtain ⟨A2,r,s3,hs2,hA2,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := (selectedAncestorFourSix% growing_six_sixteen)
    p A1 q r hp hA1 hq hr hy1 he1 hy2
  have hp0 : p=0 := h1.1
  have hA1nine : A1=9 := h1.2.1
  have hr1 : r=1 := h1.2.2.2
  have hA0six : A0=6 := by simpa [hp0] using h0.1
  have hlow1 : SevenColumn.carry A1 p=0 := by
    rw [hA1nine,hp0]
    all_goals decide +kernel
  rw [hlow1,hA1nine,hr1] at he2
  rw [hlow1,hr1] at tail2
  obtain ⟨_A3,d,_s4,_hs3,_hA3,hd,hy3,_he3,_tail3⟩ := overflow_uncons tail2
  have h2 := (selectedAncestorFourSix% nine_to_five) A2 d hA2 hd hy3 he2
  rw [h2.2,h2.1] at tail2
  exact ⟨s3,by rw [hs0,hs1,hs2,hA0six,hA1nine,h2.1],tail2⟩

private theorem twelve_after_three
    (d B e f : Nat) (hd : d<2) (hB : B<19) (he : e<2) (hf : f<2)
    (hy : SevenColumn.carry B f=e)
    (hout : 12=SevenColumn.lowDigit B d+SevenColumn.lowDigit (3+9*d) e) :
    B=9+9*e ∧ SevenColumn.carry B d=e ∧
      (d=1 → e=1) ∧ (e=0 → f=0) := by
  have _bounds_preserved : B<19 ∧ d<2 ∧ e<2 ∧ f<2 := ⟨hB,hd,he,hf⟩
  have hdelay : SevenColumn.lowDigit (3+9*d) e+d=3+e := by
    have hquot : (3+9*d+e)/10=d := by omega
    have hb := Nat.mod_add_div (3+9*d+e) 10
    rw [hquot] at hb
    unfold SevenColumn.lowDigit
    omega
  have hbd := Nat.mod_add_div (B+d) 10
  change SevenColumn.lowDigit B d+10*SevenColumn.carry B d=B+d at hbd
  have hbf := Nat.mod_add_div (B+f) 10
  change SevenColumn.lowDigit B f+10*SevenColumn.carry B f=B+f at hbf
  rw [hy] at hbf
  have hlowd : SevenColumn.lowDigit B d<10 := Nat.mod_lt _ (by decide)
  have hlowf : SevenColumn.lowDigit B f<10 := Nat.mod_lt _ (by decide)
  have hcarryupper : SevenColumn.carry B d≤1 := by
    unfold SevenColumn.carry
    omega
  have hlinear : B+e=9+10*SevenColumn.carry B d := by omega
  have hforward : SevenColumn.carry B d=e := by omega
  have hvalue : B=9+9*e := by omega
  exact ⟨hvalue,hforward,by intro hd1; omega,by intro he0; omega⟩

private theorem growing_nine_twelve_seventh
    (n : Nat) (hn : n<2) (s : List Nat)
    (h : OverflowTail [9,12,15+2*n] s 15 1 1) :
    ∃ d e f, d<2 ∧ e<2 ∧ f<2 ∧
      s=[3+9*d,9+9*e,6+2*n+9*f] ∧
      (d=1 → e=1) ∧ (e=0 → f=0) := by
  obtain ⟨A,d,s1,hs0,hA,hd,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,e,s2,hs1,hB,he,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 6 3 1 A d e
    (by decide) (by decide) (by decide) hA hd he hy0 he0 hy1
  rw [h0.2,h0.1] at he1
  rw [h0.2] at tail1
  obtain ⟨C,f,_s3,hs2,hC,hf,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := twelve_after_three d B e f hd hB he hf hy2 he1
  rw [h1.2.1,h1.1] at he2
  rw [h1.1] at hy2
  cases tail2 with
  | nil terminal =>
    obtain ⟨g,hg,hy3⟩ := terminal
    have h2 := growing_source_balance 9 (6+2*n) e C f g
      (by omega) (by omega) he hC hf hg hy2
      (by simpa only [← Nat.add_assoc] using he2) hy3
    exact ⟨d,e,f,hd,he,hf,
      by rw [hs0,hs1,hs2,h0.1,h1.1,h2.1],h1.2.2.1,h1.2.2.2⟩

private theorem growing_fourteen_twelve_seventh
    (n : Nat) (hn : n<2) (s : List Nat)
    (h : OverflowTail [14,12,5+2*n] s 15 1 1) :
    ∃ d e f, d<2 ∧ e<2 ∧ f<2 ∧
      s=[8+9*d,4+9*e,1+2*n+9*f] := by
  obtain ⟨A,d,s1,hs0,hA,hd,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,e,s2,hs1,hB,he,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 6 8 1 A d e
    (by decide) (by decide) (by decide) hA hd he hy0 he0 hy1
  rw [h0.2,h0.1] at he1
  rw [h0.1] at hy1
  rw [h0.2] at tail1
  obtain ⟨C,f,_s3,hs2,hC,hf,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 8 4 d B e f
    (by decide) (by decide) hd hB he hf hy1 he1 hy2
  rw [h1.2,h1.1] at he2
  rw [h1.1] at hy2
  cases tail2 with
  | nil terminal =>
    obtain ⟨g,hg,hy3⟩ := terminal
    have h2 := growing_source_balance 4 (1+2*n) e C f g
      (by omega) (by omega) he hC hf hg hy2
      (by simpa only [← Nat.add_assoc] using he2) hy3
    exact ⟨d,e,f,hd,he,hf,by rw [hs0,hs1,hs2,h0.1,h1.1,h2.1]⟩

def SelectedGrowingSeventhCases (n : Nat) (q : Nat → Nat) : Prop :=
  (∃ d e f, d<2 ∧ e<2 ∧ f<2 ∧
    wordPrefix q 7=[13,6,9,15,3+9*d,9+9*e,6+2*n+9*f] ∧
    (d=1 → e=1) ∧ (e=0 → f=0)) ∨
  (∃ d e f, d<2 ∧ e<2 ∧ f<2 ∧
    wordPrefix q 7=[13,6,9,15,8+9*d,4+9*e,1+2*n+9*f])

private theorem actual_four_ten_selected_seventh_growing_predecessor
    (t L n : Nat) (d : Nat → Nat) (hL : 12≤L) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[4,10,16,5,9,12,15+2*n] ∨
      wordPrefix (columnSum d L) 7=[4,10,16,5,14,12,5+2*n]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 11≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      SelectedGrowingSeventhCases n (columnSum e K) ∧ t-1<t := by
  have hp4 : wordPrefix (columnSum d L) 4=[4,10,16,5] := by
    rcases hp with hp9|hp14
    · have h := congrArg (fun xs : List Nat => xs.take 4) hp9
      exact h
    · have h := congrArg (fun xs : List Nat => xs.take 4) hp14
      exact h
  obtain ⟨e,K,he,hKL,_hK,hw,hcols,ho,hage⟩ :=
    actual_four_ten_sixteen_five_growing_predecessor t L d (by omega) hd hp4
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hi := (selectedAncestorSeventh% image_seven) q K L d (by omega) hcols
  have hip4 := congrArg (fun xs : List Nat => xs.take 4) hi
  change wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 at hip4
  rw [hp4] at hip4
  have hhead : q 0=13 := (growing_four_frame 4 10 16 5
    (by decide) (by decide) q K ha (by omega) ho hip4).1
  have hc : SelectedGrowingSeventhCases n q := by
    rcases hp with hp9|hp14
    · have hout := hi.trans hp9
      have ht := four_ten_growing_seven_tail 9 12 (15+2*n) K q ha (by omega) ho hout
      obtain ⟨rest,hs,htail⟩ := four_ten_growing_three_source 9 12 (15+2*n)
        (segment q 1 6) ht
      obtain ⟨a,b,c,ha,hb,hc,hrest,hab,hbc⟩ :=
        growing_nine_twelve_seventh n hn rest htail
      apply Or.inl
      refine ⟨a,b,c,ha,hb,hc,?_,hab,hbc⟩
      change q 0::segment q 1 6=[13,6,9,15,3+9*a,9+9*b,6+2*n+9*c]
      rw [hhead,hs,hrest]
    · have hout := hi.trans hp14
      have ht := four_ten_growing_seven_tail 14 12 (5+2*n) K q ha (by omega) ho hout
      obtain ⟨rest,hs,htail⟩ := four_ten_growing_three_source 14 12 (5+2*n)
        (segment q 1 6) ht
      obtain ⟨a,b,c,ha,hb,hc,hrest⟩ :=
        growing_fourteen_twelve_seventh n hn rest htail
      apply Or.inr
      refine ⟨a,b,c,ha,hb,hc,?_⟩
      change q 0::segment q 1 6=[13,6,9,15,8+9*a,4+9*b,1+2*n+9*c]
      rw [hhead,hs,hrest]
  exact ⟨e,K,he,hKL,by omega,hw,hcols,ho,hc,hage⟩

private theorem thirteen_six_nine_fifteen_nongrowing_head
    (p s : List Nat) (h : NoOverflow (13::6::9::15::p) s 0 0) :
    (∃ rest, s=6::13::4::7::rest) ∨
    (∃ rest, s=6::13::9::7::rest ∧ NoOverflow p rest 0 0) := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=6 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 13 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=13 ∧ z1=0 ∧ SevenColumn.carry A1 0=1 := by
    simpa using nongrowing_inverse_unique 6 A1 0 1 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  rcases nine_lower_one_reverse_zero A2 z2 hA2 hz2 hy2 he2 with h2four|h2nine
  · rw [h2four.2.2,h2four.2.1] at tail2
    obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
    have h3 : A3=7 ∧ z3=1 ∧ SevenColumn.carry A3 0=0 := by
      simpa using nongrowing_inverse_unique 15 A3 0 0 z3
        (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
    exact Or.inl ⟨s4,by rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2four.1,h3.1]⟩
  · rw [h2nine.2.2,h2nine.2.1] at tail2
    obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : A3=7 ∧ z3=0 ∧ SevenColumn.carry A3 1=0 := by
      simpa using nongrowing_inverse_unique 15 A3 1 0 z3
        (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
    rw [h3.2.2,h3.2.1] at tail3
    exact Or.inr ⟨s4,by rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2nine.1,h3.1],tail3⟩

private theorem eighteen_reverse_one_false
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 18=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) : False := by
  have hd : (A+z)/10=1 := hy
  by_cases h9 : A=9
  · have hz1 : z=1 := by omega
    have hb : 18=9 := by simpa [h9,hz1,SevenColumn.lowDigit] using he
    omega
  · have hlarge : 10≤A := by omega
    have hd0 : A/10=1 := by omega
    unfold SevenColumn.lowDigit at he
    omega

private theorem last_selected_lower_zero
    (n f y A z : Nat) (hn : n<2) (hf : f<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=y)
    (he : 1+2*n+9*f=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=n+5*f+10*y := by
  have hs := nongrowing_inverse_unique (1+2*n+9*f) A 0 y z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  have hv := hs.1
  have hfc : f=0 ∨ f=1 := by omega
  rcases hfc with rfl|rfl <;> omega

private theorem last_selected_lower_one
    (n f A z : Nat) (hn : n<2) (hf : f<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 1+2*n+9*f=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=n+4*f := by
  have hs := nongrowing_inverse_unique (1+2*n+9*f) A 1 0 z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  have hv := hs.1
  have hfc : f=0 ∨ f=1 := by omega
  rcases hfc with rfl|rfl <;> omega

private theorem three_nine_selected_tail
    (n : Nat) (hn : n<2) (s : List Nat)
    (h : NoOverflow [3,9,6+2*n] s 0 0) :
    s=[1,9,13+n] ∨ s=[1,14,12+n] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  rcases (selectedAncestorSixThirteen% nine_low_zero_high_one) B w hB hw hy1 he1
    with h1large|h1nine
  · rw [h1large.2.2,h1large.2.1] at tail1
    obtain ⟨C,u,_s3,hs2,hC,hu,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 := nongrowing_inverse_unique (6+2*n) C 1 1 u
      (by omega) (by omega) (by omega) hC (by decide) hu hy2 he2
    have hv := h2.1
    have hCeq : C=12+n := by omega
    cases tail2
    exact Or.inr (by rw [hs0,hs1,hs2,h0.1,h1large.1,hCeq])
  · rw [h1nine.2.2,h1nine.2.1] at tail1
    obtain ⟨C,u,_s3,hs2,hC,hu,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 := nongrowing_inverse_unique (6+2*n) C 0 1 u
      (by omega) (by omega) (by omega) hC (by decide) hu hy2 he2
    have hv := h2.1
    have hCeq : C=13+n := by omega
    cases tail2
    exact Or.inl (by rw [hs0,hs1,hs2,h0.1,h1nine.1,hCeq])

private theorem three_eighteen_tail_false
    (C : Nat) (s : List Nat) (h : NoOverflow [3,18,C] s 0 0) : False := by
  obtain ⟨A,z,_s1,_hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,_s2,_hs1,hB,hw,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  exact eighteen_reverse_one_false B w hB hw hy1 he1

private theorem twelve_eighteen_selected_tail
    (n f : Nat) (hn : n<2) (hf : f<2) (s : List Nat)
    (h : NoOverflow [12,18,6+2*n+9*f] s 0 0) :
    ∃ C, C≤8 ∧ s=[6,9,C] := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=6 ∧ z=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 12 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := eighteen_zero_zero B w hB hw hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,u,_s3,hs2,hC,hu,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nongrowing_inverse_unique (6+2*n+9*f) C 0 0 u
    (by omega) (by omega) (by omega) hC (by decide) hu hy2 he2
  have hv := h2.1
  have hC8 : C≤8 := by omega
  cases tail2
  exact ⟨C,hC8,by rw [hs0,hs1,hs2,h0.1,h1.1]⟩

private theorem first_eight_seventeen
    (d A z : Nat) (hd : d<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 8+9*d=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    A=4+4*d ∧ z=d ∧ SevenColumn.carry A 0=0 := by
  have hdc : d=0 ∨ d=1 := by omega
  rcases hdc with rfl|rfl
  · simpa using nongrowing_inverse_unique 8 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he
  · simpa using nongrowing_inverse_unique 17 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he

private theorem second_four_thirteen
    (d e B z : Nat) (he : e<2) (hB : B<19) (hz : z<2)
    (hy : SevenColumn.carry B z=d)
    (hout : 4+9*e=SevenColumn.lowDigit B 0+SevenColumn.lowDigit B z) :
    B=2+4*e+10*d ∧ z=e ∧ SevenColumn.carry B 0=d := by
  have hs := nongrowing_inverse_unique (4+9*e) B 0 d z
    (by omega) (by omega) (by omega) hB (by decide) hz hy hout
  have hv := hs.1
  have hzv := hs.2.1
  have hec : e=0 ∨ e=1 := by omega
  refine ⟨?_,?_,hs.2.2⟩
  · rcases hec with rfl|rfl <;> omega
  · rcases hec with rfl|rfl <;> omega

private theorem eight_or_seventeen_selected_tail
    (n d e f : Nat) (hn : n<2) (hd : d<2) (he : e<2) (hf : f<2)
    (s : List Nat)
    (h : NoOverflow [8+9*d,4+9*e,1+2*n+9*f] s 0 0) :
    s=[4,2,n+5*f] ∨ s=[4,6,10+n+5*f] ∨
      s=[8,12,n+4*f] ∨ (∃ rest, s=8::16::rest) := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 := first_eight_seventeen d A z hd hA hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := second_four_thirteen d e B w he hB hw hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  have hdc : d=0 ∨ d=1 := by omega
  have hec : e=0 ∨ e=1 := by omega
  rcases hdc with rfl|rfl
  · obtain ⟨C,u,_s3,hs2,hC,hu,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 := last_selected_lower_zero n f e C u hn hf hC hu hy2 he2
    have hA4 : A=4 := by simpa using h0.1
    cases tail2
    rcases hec with rfl|rfl
    · have hB2 : B=2 := by simpa using h1.1
      have hCeq : C=n+5*f := by simpa using h2
      exact Or.inl (by rw [hs0,hs1,hs2,hA4,hB2,hCeq])
    · have hB6 : B=6 := by simpa using h1.1
      have hCeq : C=10+n+5*f := by omega
      exact Or.inr (Or.inl (by rw [hs0,hs1,hs2,hA4,hB6,hCeq]))
  · have hA8 : A=8 := by simpa using h0.1
    rcases hec with rfl|rfl
    · have hB12 : B=12 := by simpa using h1.1
      obtain ⟨C,u,_s3,hs2,hC,hu,hy2,he2,tail2⟩ := nongrowing_uncons tail1
      have h2 := last_selected_lower_one n f C u hn hf hC hu hy2 he2
      cases tail2
      exact Or.inr (Or.inr (Or.inl (by rw [hs0,hs1,hs2,hA8,hB12,h2])))
    · have hB16 : B=16 := by simpa using h1.1
      exact Or.inr (Or.inr (Or.inr ⟨s2,by rw [hs0,hs1,hA8,hB16]⟩))

private theorem actual_thirteen_six_nine_fifteen_tail
    (t K : Nat) (d : Nat → Nat) (hK : 5≤K)
    (hd : Canonical (orbit 196 t) d K)
    (p : List Nat)
    (h : NoOverflow (13::6::9::15::p) (wordPrefix (columnSum d K) 7) 0 0) :
    ∃ rest, wordPrefix (columnSum d K) 7=6::13::9::7::rest ∧
      NoOverflow p rest 0 0 := by
  rcases thirteen_six_nine_fifteen_nongrowing_head p
    (wordPrefix (columnSum d K) 7) h with hbad|hgood
  · obtain ⟨rest,hs⟩ := hbad
    have hp4 := congrArg (fun xs : List Nat => xs.take 4) hs
    change wordPrefix (columnSum d K) 4=[6,13,4,7] at hp4
    exact False.elim (Actual196SixThirteenFourSevenObstruction.actual_six_thirteen_four_seven_impossible
      t K d hK hd hp4)
  · exact hgood

def SelectedRemainingSeventhCases (n : Nat) (q : Nat → Nat) : Prop :=
  wordPrefix q 7=[6,13,9,7,1,9,13+n] ∨
  (∃ f, f<2 ∧
    (wordPrefix q 7=[6,13,9,7,4,2,n+5*f] ∨
     wordPrefix q 7=[6,13,9,7,4,6,10+n+5*f] ∨
     wordPrefix q 7=[6,13,9,7,8,12,n+4*f]))

private theorem actual_first_growing_case_remaining
    (t K n a b c : Nat) (d : Nat → Nat) (rest : List Nat)
    (hK : 8≤K) (hn : n<2) (ha : a<2) (hb : b<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d K)
    (hs : wordPrefix (columnSum d K) 7=6::13::9::7::rest)
    (ht : NoOverflow [3+9*a,9+9*b,6+2*n+9*c] rest 0 0)
    (hab : a=1 → b=1) (hbc : b=0 → c=0) :
    wordPrefix (columnSum d K) 7=[6,13,9,7,1,9,13+n] := by
  have hac : a=0 ∨ a=1 := by omega
  rcases hac with rfl|rfl
  · have hbcases : b=0 ∨ b=1 := by omega
    rcases hbcases with rfl|rfl
    · have hc0 : c=0 := hbc rfl
      subst c
      change NoOverflow [3,9,6+2*n] rest 0 0 at ht
      rcases three_nine_selected_tail n hn rest ht with hgood|hbad
      · rw [hs,hgood]
      · have hp : wordPrefix (columnSum d K) 7=[6,13,9,7,1,14,12+n] := by
          rw [hs,hbad]
        exact False.elim (actual_six_thirteen_one_fourteen_selected_seventh_impossible
          t K (12+n) d hK (by omega) (by omega) hd hp)
    · change NoOverflow [3,18,6+2*n+9*c] rest 0 0 at ht
      exact False.elim (three_eighteen_tail_false (6+2*n+9*c) rest ht)
  · have hb1 : b=1 := hab rfl
    subst b
    change NoOverflow [12,18,6+2*n+9*c] rest 0 0 at ht
    obtain ⟨u,hu,hrest⟩ := twelve_eighteen_selected_tail n c hn hc rest ht
    have hp : wordPrefix (columnSum d K) 7=[6,13,9,7,6,9,u] := by rw [hs,hrest]
    exact False.elim (actual_six_thirteen_six_nine_small_seventh_impossible
      t K u d hK hu hd hp)

private theorem actual_second_growing_case_remaining
    (t K n a b c : Nat) (d : Nat → Nat) (rest : List Nat)
    (hK : 8≤K) (hn : n<2) (ha : a<2) (hb : b<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d K)
    (hs : wordPrefix (columnSum d K) 7=6::13::9::7::rest)
    (ht : NoOverflow [8+9*a,4+9*b,1+2*n+9*c] rest 0 0) :
    wordPrefix (columnSum d K) 7=[6,13,9,7,4,2,n+5*c] ∨
    wordPrefix (columnSum d K) 7=[6,13,9,7,4,6,10+n+5*c] ∨
    wordPrefix (columnSum d K) 7=[6,13,9,7,8,12,n+4*c] := by
  rcases eight_or_seventeen_selected_tail n a b c hn ha hb hc rest ht
    with h42|h46|h812|hbad
  · exact Or.inl (by rw [hs,h42])
  · exact Or.inr (Or.inl (by rw [hs,h46]))
  · exact Or.inr (Or.inr (by rw [hs,h812]))
  · obtain ⟨s,hbad⟩ := hbad
    have hseven : wordPrefix (columnSum d K) 7=6::13::9::7::8::16::s := by
      rw [hs,hbad]
    have hp6 := congrArg (fun xs : List Nat => xs.take 6) hseven
    change wordPrefix (columnSum d K) 6=[6,13,9,7,8,16] at hp6
    exact False.elim (Actual196SixThirteenNineSevenRefinement.actual_six_thirteen_nine_seven_eight_large_impossible
      t K 16 d (by omega) (by decide) hd hp6)

private theorem actual_selected_growing_seventh_predecessor
    (t L n : Nat) (d : Nat → Nat) (hL : 11≤L) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : SelectedGrowingSeventhCases n (columnSum d L)) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 11≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      SelectedRemainingSeventhCases n (columnSum e K) ∧ t-1<t := by
  have hp4 : wordPrefix (columnSum d L) 4=[13,6,9,15] := by
    rcases hp with h9|h14
    · obtain ⟨a,b,c,_ha,_hb,_hc,hpre,_hab,_hbc⟩ := h9
      exact congrArg (fun xs : List Nat => xs.take 4) hpre
    · obtain ⟨a,b,c,_ha,_hb,_hc,hpre⟩ := h14
      exact congrArg (fun xs : List Nat => xs.take 4) hpre
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp4
  change columnSum d L 0=13 at h0
  have hc0 : nextColumns q K 0=columnSum d L 0 := hcols 0 (by omega)
  have hout : nextColumns q K 0=13 := hc0.trans h0
  have ho := forward_head_gt_ten_nongrowing q K ha
    (by rw [hout]; all_goals decide +kernel)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hi := (selectedAncestorSeventh% image_seven) q K L d (by omega) hcols
  have hremaining : SelectedRemainingSeventhCases n q := by
    rcases hp with h9|h14
    · obtain ⟨a,b,c,ha,hb,hc,hpre,hab,hbc⟩ := h9
      have hip := hi.trans hpre
      have hno := nongrowing_prefix q K 7
        [13,6,9,15,3+9*a,9+9*b,6+2*n+9*c]
        (canonical_admissible _ _ _ he) (by omega) ho hip
      obtain ⟨rest,hs,htail⟩ := actual_thirteen_six_nine_fifteen_tail
        (t-1) K e (by omega) he [3+9*a,9+9*b,6+2*n+9*c] hno
      exact Or.inl (actual_first_growing_case_remaining
        (t-1) K n a b c e rest (by omega) hn ha hb hc he hs htail hab hbc)
    · obtain ⟨a,b,c,ha,hb,hc,hpre⟩ := h14
      have hip := hi.trans hpre
      have hno := nongrowing_prefix q K 7
        [13,6,9,15,8+9*a,4+9*b,1+2*n+9*c]
        (canonical_admissible _ _ _ he) (by omega) ho hip
      obtain ⟨rest,hs,htail⟩ := actual_thirteen_six_nine_fifteen_tail
        (t-1) K e (by omega) he [8+9*a,4+9*b,1+2*n+9*c] hno
      exact Or.inr ⟨c,hc,actual_second_growing_case_remaining
        (t-1) K n a b c e rest (by omega) hn ha hb hc he hs htail⟩
  exact ⟨e,K,he,hKL,by omega,hw,hcols,ho,hremaining,by omega⟩

def SelectedSeventhActualAncestors
    (t L n : Nat) (r : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) r L ∧ 12≤L ∧ n<2 ∧
  wordPrefix (columnSum r L) 7=[18,3,7,5,9,12,2+9*n] ∧
  ∃ a A b B c C d D,
    Canonical (orbit 196 (t-1)) a A ∧
    Canonical (orbit 196 ((t-1)-1)) b B ∧
    Canonical (orbit 196 (((t-1)-1)-1)) c C ∧
    Canonical (orbit 196 ((((t-1)-1)-1)-1)) d D ∧
    A=L ∧ B=A ∧ C+1=B ∧ D=C ∧
    12≤A ∧ 12≤B ∧ 11≤C ∧ 11≤D ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    ((t-1)-1)-1<(t-1)-1 ∧
    (((t-1)-1)-1)-1<((t-1)-1)-1 ∧
    nextWidth (columnSum a A) A=L ∧
    nextWidth (columnSum b B) B=A ∧
    nextWidth (columnSum c C) C=B ∧
    nextWidth (columnSum d D) D=C ∧
    (∀ k, k<L → nextColumns (columnSum a A) A k=columnSum r L k) ∧
    (∀ k, k<A → nextColumns (columnSum b B) B k=columnSum a A k) ∧
    (∀ k, k<B → nextColumns (columnSum c C) C k=columnSum b B k) ∧
    (∀ k, k<C → nextColumns (columnSum d D) D k=columnSum c C k) ∧
    DecimalDigits.carry (columnSum a A) A=0 ∧
    DecimalDigits.carry (columnSum b B) B=0 ∧
    DecimalDigits.carry (columnSum c C) C=1 ∧
    DecimalDigits.carry (columnSum d D) D=0 ∧
    wordPrefix (columnSum a A) 7=[9,1,13,12,9,5,11+4*n] ∧
    (wordPrefix (columnSum b B) 7=[4,10,16,5,9,12,15+2*n] ∨
      wordPrefix (columnSum b B) 7=[4,10,16,5,14,12,5+2*n]) ∧
    SelectedGrowingSeventhCases n (columnSum c C) ∧
    SelectedRemainingSeventhCases n (columnSum d D)

theorem actual_selected_seventh_ancestors
    (t L n : Nat) (r : Nat → Nat) (hL : 7≤L) (hn : n<2)
    (hr : Canonical (orbit 196 t) r L)
    (hp : wordPrefix (columnSum r L) 7=[18,3,7,5,9,12,2+9*n]) :
    SelectedSeventhActualAncestors t L n r := by
  obtain ⟨a,A,ha,hAL,hA,hnexta,hmapa,hmodea,hpa,hagea⟩ :=
    actual_selected_head_eighteen_predecessor t L n r hL hn hr hp
  obtain ⟨b,B,hb,hBA,hB,hnextb,hmapb,hmodeb,hpb,hageb⟩ :=
    actual_nine_one_selected_seventh_predecessor (t-1) A n a hA hn ha hpa
  obtain ⟨c,C,hc,hCB,hC,hnextc,hmapc,hmodec,hpc,hagec⟩ :=
    actual_four_ten_selected_seventh_growing_predecessor
      ((t-1)-1) B n b hB hn hb hpb
  obtain ⟨d,D,hd,hDC,hD,hnextd,hmapd,hmoded,hpd,haged⟩ :=
    actual_selected_growing_seventh_predecessor
      (((t-1)-1)-1) C n c hC hn hc hpc
  refine ⟨hr,?_,hn,hp,a,A,b,B,c,C,d,D,
    ha,hb,hc,hd,hAL,hBA,hCB,hDC,hA,hB,hC,hD,
    hagea,hageb,hagec,haged,hnexta,hnextb,hnextc,hnextd,
    hmapa,hmapb,hmapc,hmapd,hmodea,hmodeb,hmodec,hmoded,hpa,hpb,hpc,hpd⟩
  simpa only [hAL] using hA

end Actual196FirstGrowingFifteenSelectedSeventhAncestor

#print axioms Actual196FirstGrowingFifteenSelectedSeventhAncestor.actual_selected_seventh_ancestors
