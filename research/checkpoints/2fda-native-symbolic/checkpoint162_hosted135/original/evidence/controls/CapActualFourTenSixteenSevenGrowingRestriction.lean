import Lean
import P196.CapActualTwoFiveEightLowFourthObstruction
import P196.Actual196NineOneThirteenTwelveFourSixObstruction

/-!
Keep the SAME actual predecessor of [4,10,16,7].
The nongrowing arm would be the newly excluded actual [2,5,8,3].
The genuine growing source is [13,6,9,17], retaining its source-nine column.
The accepted b3b20 growing_six_sixteen private API is called, not rebuilt.
Existing predecessor and three-column extraction layouts receive zero new credit.
This is an actual mode/source restriction, not an exclusion of the growing arm.
-/
namespace CapActualFourTenSixteenSevenGrowingRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open CapActualTwoFiveEightLowFourthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capLowFourthB3%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196NineOneThirteenTwelveFourSixObstruction
    (`Actual196NineOneThirteenTwelveFourSixObstruction ++ n.getId)))

private theorem four_ten_sixteen_seven_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,10,16,7] s 0 0) :
    ∃ rest, s = 2 :: 5 :: 8 :: 3 :: rest := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 4 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha02 : a0 = 2 := by simpa using hfirst
  have hz00 : z0 = 0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 10 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha15 : a1 = 5 := by simpa using hsecond
  have hz10 : z1 = 0 := by simpa using hport1
  rw [hlow1,hz10] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hthird,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 16 a2 0 0 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have ha28 : a2 = 8 := by simpa using hthird
  have hz20 : z2 = 0 := by simpa using hport2
  rw [hlow2,hz20] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hfourth,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique 7 a3 0 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have ha33 : a3 = 3 := by simpa using hfourth
  exact ⟨s4,by rw [hs0,hs1,hs2,hs3,ha02,ha15,ha28,ha33]⟩

private theorem four_ten_sixteen_seven_growing_source
    (s : List Nat) (h : OverflowTail [10,16,7] s 13 1 1) :
    s = [6,9,17] := by
  obtain ⟨a,b,c,p,q,r,n,hs,ha,hb,hc,hp,hq,hr,hn,
    hy0,he0,hy1,he1,hy2,he2,hy3⟩ :=
    overflow_three_view 10 16 7 13 s h
  obtain ⟨haeq,halow⟩ := growing_source_balance 4 6 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  obtain ⟨hp0,hb9,_hq1,hr1⟩ :=
    (capLowFourthB3% growing_six_sixteen) p b q r hp hb hq hr hy1 he1 hy2
  have ha6 : a=6 := by omega
  have hc17 : c=17 := by
    rw [ha6,hb9,hr1] at he2
    rw [hr1] at hy3
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at he2 hy3
    omega
  simpa only [ha6,hb9,hc17] using hs

theorem actual_four_ten_sixteen_seven_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,10,16,7]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,6,9,17] := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hn : DecimalDigits.carry q K≠0 := by
    intro hz
    have hno := nongrowing_prefix q K 4 [4,10,16,7] ha hK hz hip
    obtain ⟨_rest,hs⟩ := four_ten_sixteen_seven_nongrowing_source _ hno
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
    change q 0=2 at h0
    change q 1=5 at h1
    change q 2=8 at h2
    change q 3=3 at h3
    have hsource : wordPrefix q 4=[2,5,8,3] := by
      rw [prefix_four,h0,h1,h2,h3]
    have hKL : K=L := by
      have hwidth := hw
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hz] at hwidth
      exact hwidth
    exact actual_two_five_eight_low_fourth_impossible (t-1) K 3 e
      (by omega) (by decide) he hsource
  have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (by omega)
  have ho : DecimalDigits.carry q K=1 := by omega
  have hKL : K+1=L := by
    have hwidth := hw
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
    rw [if_neg hn] at hwidth
    exact hwidth
  obtain ⟨hq0,htail⟩ := growing_four_frame 4 10 16 7 (by decide) (by decide)
    q K ha hK ho hip
  have hs := four_ten_sixteen_seven_growing_source _ htail
  have hq1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have hq2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have hq3 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change q 0=13 at hq0
  change q 1=6 at hq1
  change q 2=9 at hq2
  change q 3=17 at hq3
  have hsource : wordPrefix q 4=[13,6,9,17] := by
    rw [prefix_four,hq0,hq1,hq2,hq3]
  have hKne : K≠4 := by
    intro heq
    have hreflect := ha.2.2.2.1 0 (by omega)
    rw [heq] at hreflect
    change q 0=q 3 at hreflect
    rw [hq0,hq3] at hreflect
    omega
  exact ⟨e,K,he,by omega,hKL,hw,hcols,ho,hsource⟩

#print axioms actual_four_ten_sixteen_seven_growing_predecessor

end CapActualFourTenSixteenSevenGrowingRestriction
