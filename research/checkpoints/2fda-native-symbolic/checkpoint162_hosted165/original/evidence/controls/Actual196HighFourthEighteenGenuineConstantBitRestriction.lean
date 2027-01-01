import P196.Actual196HighFourthEighteenGenuineConstantGrowing
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFourteenElevenSixObstruction

namespace Actual196HighFourthEighteenGenuineConstantBitRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TwoFourteenOuterOneZero
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)
open Actual196HighFourthEighteenGenuineConstantGrowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_fourteen_eleven_seven_four_source
    (s : List Nat) (h : NoOverflow [14,11,7,4] s 0 0) :
    s=[7,5,13,11] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 14 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=5 ∧ z1=1 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 11 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=13 ∧ z2=1 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 7 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=11 ∧ z3=1 ∧ SevenColumn.carry A3 1=1 := by
    simpa using nongrowing_inverse_unique 4 A3 1 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3.1]


private theorem nongrowing_seven_five_thirteen_eleven_source
    (s : List Nat) (h : NoOverflow [7,5,13,11] s 0 0) :
    s=[3,12,16,5] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=3 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 7 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=12 ∧ z1=1 ∧ SevenColumn.carry A1 0=1 := by
    simpa using nongrowing_inverse_unique 5 A1 0 1 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=16 ∧ z2=0 ∧ SevenColumn.carry A2 1=1 := by
    simpa using nongrowing_inverse_unique 13 A2 1 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=5 ∧ z3=0 ∧ SevenColumn.carry A3 1=0 := by
    simpa using nongrowing_inverse_unique 11 A3 1 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,h0.1,h1.1,h2.1,h3.1]


private theorem actual_seven_five_thirteen_eleven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,5,13,11]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hm,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 7 5 13 11 d hL hd hp
      (fun q K ha hK hip =>
        short_forward_nongrowing 7 [5,13,11] (by decide) (by decide)
          (five_family_seven_five_growing_impossible [13,11])
          q K ha (by change 4≤K; exact hK) hip)
  subst K
  have hs := nongrowing_seven_five_thirteen_eleven_source _ hno
  exact actual_five_family_three_twelve_sixteen_small_impossible
    (t-1) L 5 e hL (by decide) he hs

theorem actual_fourteen_eleven_seven_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[14,11,7,4]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hm,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 14 11 7 4 d hL hd hp
      (fun q K ha _hK hip => by
        have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hip
        change nextColumns q K 0=14 at h0
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  subst K
  have hs := nongrowing_fourteen_eleven_seven_four_source _ hno
  exact actual_seven_five_thirteen_eleven_impossible (t-1) L e hL he hs

theorem actual_five_seven_nine_eleven_growing_history_restricted
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,7,9,11]) :
    8≤L ∧ ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      ∃ p z r n, FiveTwelveGrowingPorts (columnSum e K) K p z r n ∧
        DecimalDigits.carry (columnSum e K) 4=r ∧
        wordPrefix (columnSum e K) 4=[14,2+9*p,7+9*z,4+9*r] ∧
        (K=7 → r=0 ∧ n=z) ∧
        (p=0 ∨ z=1 ∨ r=1) := by
  obtain ⟨hL8,e,K,he,hKL,hK,hw,hm,hg,p,z,r,n,hports,hc4,hs,hseven⟩ :=
    actual_five_seven_nine_eleven_growing_history t L d hL hd hp
  have hrestrict : p=0 ∨ z=1 ∨ r=1 := by
    by_cases hpzero : p=0
    · exact Or.inl hpzero
    · have hpbit := hports.1
      have hpone : p=1 := by omega
      by_cases hzone : z=1
      · exact Or.inr (Or.inl hzone)
      · have hzbit := hports.2.1
        have hzzero : z=0 := by omega
        by_cases hrone : r=1
        · exact Or.inr (Or.inr hrone)
        · have hrbit := hports.2.2.1
          have hrzero : r=0 := by omega
          have hbad : wordPrefix (columnSum e K) 4=[14,11,7,4] := by
            simpa only [hpone,hzzero,hrzero,Nat.mul_one,Nat.mul_zero,Nat.add_zero,
              Nat.reduceAdd] using hs
          exact False.elim (actual_fourteen_eleven_seven_four_impossible
            (t-1) K e (by omega) he hbad)
  exact ⟨hL8,e,K,he,hKL,hK,hw,hm,hg,p,z,r,n,hports,hc4,hs,hseven,hrestrict⟩

end Actual196HighFourthEighteenGenuineConstantBitRestriction

#print axioms Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_fourteen_eleven_seven_four_impossible
#print axioms Actual196HighFourthEighteenGenuineConstantBitRestriction.actual_five_seven_nine_eleven_growing_history_restricted
