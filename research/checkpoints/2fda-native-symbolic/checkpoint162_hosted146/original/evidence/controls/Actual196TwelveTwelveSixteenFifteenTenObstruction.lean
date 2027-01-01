import Lean
import P196.CapActualThreeSevenSixNineSeventeenObstruction
import P196.Actual196HeadEighteenZeroZeroFourteenObstruction

/-!
An actual obstruction used by the remaining head18 zero-zero family.
The nongrowing predecessor of [12,12,6,16,15,10] is the SAME actual
[6,6,3,8,7,15]. Its nongrowing mode reaches the existing [3,3,1]
obstruction; its growing mode has sixth output at most12.

The complete canonical predecessor maps are used. Source0 and source9
remain explicit through the accepted zero-residue balance. No claim is
made that the full [18,3,7,5,10,10] family is closed.
-/
namespace Actual196TwelveTwelveSixteenFifteenTenObstruction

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

macro "headFifteenTenCap%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualThreeSevenSixNineSeventeenObstruction
    (`CapActualThreeSevenSixNineSeventeenObstruction ++ n.getId)))

macro "headFifteenTenPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196HeadEighteenZeroZeroFourteenObstruction
    (`Actual196HeadEighteenZeroZeroFourteenObstruction ++ n.getId)))

private theorem growing_six_six_three_eight_seven_high_false
    (S : Nat) (hS : 13≤S) (s : List Nat)
    (h : OverflowTail [6,3,8,7,S] s 15 1 1) : False := by
  obtain ⟨A,z0,s1,_hs0,hA,hz0,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z1,s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,z2,s3,_hs2,hC,hz2,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z3,s4,_hs3,hD,hz3,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨E,z4,_s5,_hs4,_hE,hz4,hy4,he4,_tail4⟩ := overflow_uncons tail3
  have h15 : SevenColumn.lowDigit 15 z0=5+z0 := by
    unfold SevenColumn.lowDigit
    omega
  have hzero : 1=SevenColumn.lowDigit A 1+z0 := by omega
  have h0 := (headFifteenTenCap% zero_residue_source)
    A z0 z1 hA hz0 hz1 hy1 hzero
  rw [h0.2,h0.1] at he1
  rw [h0.1] at hy1
  have h1 := growing_source_balance 0 3 z0 B z1 z2
    (by decide) (by decide) hz0 hB hz1 hz2
    (by simpa only [Nat.zero_add] using hy1)
    (by simpa only [Nat.zero_add] using he1) hy2
  rw [h0.2,h1.2,h1.1] at he2
  rw [h1.1] at hy2
  have h2 := growing_source_balance 3 5 z1 C z2 z3
    (by decide) (by decide) hz1 hC hz2 hz3 hy2 he2 hy3
  rw [h0.2,h1.2,h2.2,h2.1] at he3
  rw [h2.1] at hy3
  have h3 := growing_source_balance 5 2 z2 D z3 z4
    (by decide) (by decide) hz2 hD hz3 hz4 hy3 he3 hy4
  rw [h0.2,h1.2,h2.2,h3.2,h3.1] at he4
  rw [h3.1] at hy4
  have hbound := growing_output_bounds 2 z3 S E z4 hz3 hz4 hy4 he4
  omega

private theorem nongrowing_six_six_three_source
    (s : List Nat) (h : NoOverflow [6,6,3] s 0 0) :
    s=[3,3,1] := by
  obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 6 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=1 ∧ z2=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 3 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  have hs3 : s3=[] := by cases tail2 <;> rfl
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1]
  all_goals rfl

theorem actual_six_six_three_eight_seven_sixth_bound
    (t L S : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[6,6,3,8,7,S]) :
    S≤12 := by
  apply Classical.byContradiction
  intro hnot
  have hS : 13≤S := by omega
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((headFifteenTenPrior% image_six) q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 6 [6,3,8,7,S]
    (by decide) (by decide) (growing_six_six_three_eight_seven_high_false S hS)
    q K ha (by change 6≤K; omega) hip
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hip3 := congrArg (fun xs : List Nat => xs.take 3) hip
  change wordPrefix (nextColumns q K) 3=[6,6,3] at hip3
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 3 [6,6,3] ha (by omega) ho hip3
  have hsource : wordPrefix q 3=[3,3,1] :=
    nongrowing_six_six_three_source _ hno
  exact (headFifteenTenCap% actual_three_three_small_impossible)
    (t-1) K 1 e (by omega) (by decide) (by decide) he hsource

private theorem nongrowing_twelve_twelve_six_sixteen_fifteen_ten_source
    (s : List Nat) (h : NoOverflow [12,12,6,16,15,10] s 0 0) :
    s=[6,6,3,8,7,15] := by
  obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=6 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 12 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=6 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 12 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=3 ∧ z2=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 6 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=8 ∧ z3=0 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 16 D 0 0 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,s5,hs4,hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : E=7 ∧ z4=1 ∧ SevenColumn.carry E 0=0 := by
    simpa using nongrowing_inverse_unique 15 E 0 0 z4
      (by decide) (by decide) (by decide) hE (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,z5,s6,hs5,hF,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have h5 : F=15 ∧ z5=0 ∧ SevenColumn.carry F 0=1 := by
    simpa using nongrowing_inverse_unique 10 F 0 1 z5
      (by decide) (by decide) (by decide) hF (by decide) hz5 hy5 he5
  have hs6 : s6=[] := by cases tail5 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1,h5.1]
  all_goals rfl

theorem actual_twelve_twelve_six_sixteen_fifteen_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,6,16,15,10]) :
    False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hip := ((headFifteenTenPrior% image_six) q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) hip
  change nextColumns q K 0=12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 [12,12,6,16,15,10] ha (by omega) ho hip
  have hsource : wordPrefix q 6=[6,6,3,8,7,15] :=
    nongrowing_twelve_twelve_six_sixteen_fifteen_ten_source _ hno
  have hbound := actual_six_six_three_eight_seven_sixth_bound
    (t-1) K 15 e (by omega) he hsource
  omega

end Actual196TwelveTwelveSixteenFifteenTenObstruction

#print axioms Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_six_six_three_eight_seven_sixth_bound
#print axioms Actual196TwelveTwelveSixteenFifteenTenObstruction.actual_twelve_twelve_six_sixteen_fifteen_ten_impossible
