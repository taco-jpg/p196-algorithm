import Lean
import P196.Actual196FifteenNineTwelveSixIncoming
import P196.CapActualThreeSevenSixNineSeventeenObstruction

/-! A connected six-cell exclusion for the same lower-fourth ancestry. -/
namespace Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "upperThirdSixthImage%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenNineTwelveSixIncoming
    (`Actual196FifteenNineTwelveSixIncoming ++ n.getId)))

macro "upperThirdSixthZero%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualThreeSevenSixNineSeventeenObstruction
    (`CapActualThreeSevenSixNineSeventeenObstruction ++ n.getId)))

private theorem eight_eight_eight_sixteen_nine_eighteen_growing_false
    (s : List Nat) (h : OverflowTail [8,8,16,9,18] s 17 1 1) : False := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hprev : SevenColumn.lowDigit 17 a=7+a := by
    unfold SevenColumn.lowDigit
    omega
  have hfirst : 1=SevenColumn.lowDigit A 1+a := by
    rw [hprev] at he0
    omega
  have h0 := (upperThirdSixthZero% zero_residue_source)
    A a b hA ha hb hy1 hfirst
  rw [h0.1] at hy1
  rw [h0.2,h0.1] at he1
  rw [h0.2] at tail1
  obtain ⟨C,c,_s3,_hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 0 8 a B b c
    (by decide) (by decide) ha hB hb hc
    (by simpa only [Nat.zero_add] using hy1)
    (by simpa only [Nat.zero_add] using he1) hy2
  rw [h1.1] at hy2
  rw [h1.2,h1.1] at he2
  rw [h1.2] at tail2
  obtain ⟨D,d,_s4,_hs3,hD,hd,hy3,he3,tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 8 8 b C c d
    (by decide) (by decide) hb hC hc hd hy2 he2 hy3
  rw [h2.1] at hy3
  rw [h2.2,h2.1] at he3
  rw [h2.2] at tail3
  obtain ⟨E,z,_s5,_hs4,_hE,hz,hy4,he4,_tail4⟩ := overflow_uncons tail3
  have h3 := growing_source_balance 8 1 c D d z
    (by decide) (by decide) hc hD hd hz hy3 he3 hy4
  rw [h3.1] at hy4
  rw [h3.2,h3.1] at he4
  have hbound := growing_output_bounds 1 d 18 E z hd hz hy4 he4
  omega

private theorem eight_eight_eight_sixteen_nine_eighteen_nongrowing_false
    (s : List Nat) (h : NoOverflow [8,8,8,16,9,18] s 0 0) : False := by
  obtain ⟨A,z0,_s1,_hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=4 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=4 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 8 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,_hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=4 ∧ z2=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 8 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,_hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=8 ∧ z3=0 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 16 D 0 0 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,_s5,_hs4,hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 := nine_zero_ports E z4 hE hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,z5,_s6,_hs5,hF,hz5,hy5,he5,_tail5⟩ := nongrowing_uncons tail4
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy5 he5
  omega

theorem actual_eight_eight_eight_sixteen_nine_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[8,8,8,16,9,18]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((upperThirdSixthImage% image_six) q K L d (by omega) hmap).trans hp
  have ho := short_forward_nongrowing 8 [8,8,16,9,18]
    (by decide) (by decide) eight_eight_eight_sixteen_nine_eighteen_growing_false
    q K ha (by change 6≤K; omega) hip
  have hno := nongrowing_prefix q K 6 [8,8,8,16,9,18] ha (by omega) ho hip
  exact eight_eight_eight_sixteen_nine_eighteen_nongrowing_false _ hno

private theorem sixteen_sixteen_seventeen_thirteen_zero_eighteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [16,16,17,13,0,18] s 0 0) :
    s=[8,8,8,16,9,18] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=8 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 16 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=8 ∧ z2=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 17 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=16 ∧ z3=1 ∧ SevenColumn.carry D 0=1 := by
    simpa using nongrowing_inverse_unique 13 D 0 1 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,_s5,hs4,_hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 := (upperThirdSixthZero% zero_output_cell)
    E 1 1 z4 (by decide) hz4 hy4 he4
  have hE9 : E=9 := by omega
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,z5,s6,hs5,hF,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hF18 : F=18 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy5 he5
    omega
  have hs6 : s6=[] := by cases tail5 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,hE9,hF18]

theorem actual_sixteen_sixteen_seventeen_thirteen_zero_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[16,16,17,13,0,18]) : False := by
  have had : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have hwide : 7≤L := by
    by_cases h6 : L=6
    · have hs := had.2.2.2.1 0 (by omega)
      have hi : L-1-0=5 := by omega
      rw [hi] at hs
      have hfirst : columnSum d L 0=16 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) hp
      have hlast : columnSum d L 5=18 :=
        congrArg (fun xs : List Nat => xs.getD 5 0) hp
      omega
    · omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((upperThirdSixthImage% image_six) q K L d hL hmap).trans hp
  have hhead : nextColumns q K 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 6 [16,16,17,13,0,18] ha (by omega) ho hip
  have hsource := sixteen_sixteen_seventeen_thirteen_zero_eighteen_nongrowing_source _ hno
  exact actual_eight_eight_eight_sixteen_nine_eighteen_impossible
    (t-1) K e (by omega) he hsource

end Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction

#print axioms Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction.actual_eight_eight_eight_sixteen_nine_eighteen_impossible
#print axioms Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction.actual_sixteen_sixteen_seventeen_thirteen_zero_eighteen_impossible
