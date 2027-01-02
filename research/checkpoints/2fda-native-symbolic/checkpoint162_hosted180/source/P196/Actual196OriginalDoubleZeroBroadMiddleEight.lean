import Lean
import P196.Actual196OriginalDoubleZeroMiddleEight

/-! The same eight physical steps with the initial right cell in 6..12.
The first block retains its zero-cell correlation. The second block uses
that correlation to keep the genuine source-nine branch and proves the
lower bound at cell 21 without assuming or concluding a cell-22 value.
The complete left interval and physical widths are retained. -/
namespace Actual196OriginalDoubleZeroBroadMiddleEight
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitFirstFamilyZeroSixthLink
open CapActualFirstHitNineRunLengthBound CapActualFirstHitNineRunWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196C2BOneJZeroPositiveBoundaryCoupling Actual196C2BOneSameCOriginalSuccessor
open CapActualFirstHitNineRunTopExitObstruction

open CapActualFirstHitNineRunFortyExitObstruction

open CapActualFirstHitNineRunThirtyEightExitObstruction

open CapActualFirstHitNineRunThirtyFourExitObstruction

open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open CapActualFirstHitNineRunTwentyFourContactObstruction


open CapActualFirstHitNineRunTwentyFourExitObstruction
open Actual196OneGrowthFirstHitPreimage

open CapActualFirstHitNineRunTwentyTwoContactMode

open CapActualFirstHitNineRunTwentyTwoContactObstruction


open CapActualFirstHitNineRunTwentyTwoG12Exclusion

open CapActualFirstHitNineRunTwentyTwoEightContactRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling

open CapActualFirstHitNineRunTwentyTwoEightNextRestriction

open CapActualFirstHitNineRunTwentyTwoEightFourteenExclusion

open CapActualFirstHitNineRunTwentyTwoEightWeightPruning

open CapActualFirstHitNineRunTwentyTwoEightZeroExclusion

open CapActualFirstHitNineRunTwentyTwoEightThreeExclusion


private theorem broad_growing_right_cases
    (v r : Nat) (hv : 6≤v ∧ v≤12) (hr : r≤1) :
    let f := (v+1)%10+(12+(v+r)/10)%10
    f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=9 ∨ f=10 ∨ f=11 := by
  have hc : v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  all_goals decide +kernel

private theorem broad_first_right_table
    (f a b c : Nat)
    (hf : f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=9 ∨ f=10 ∨ f=11)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) :
    let u23 := 15+(f+a)/10
    let u24 := f%10+(f+a)%10
    let t23 := u23%10+(u23+(u24+b)/10)%10
    let t24 := (u24+1)%10+(u24+b)%10
    let z23 := t23%10+(t23+(t24+c)/10)%10
    let z24 := (t24+1)%10+(t24+c)%10
    z23≤6 ∧ (z23=0 → t24=9 ∧ c=0 ∧ z24=9) := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
  all_goals rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  all_goals rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  all_goals decide +kernel

private theorem broad_first_right_boundary
    (F U T Z : Nat → Nat) (K : Nat)
    (hfa : Admissible K F) (hua : Admissible K U) (hta : Admissible K T)
    (hK : 30<K)
    (hmF : carry F K=0) (hmU : carry U K=0) (hmT : carry T K=0)
    (hmapU : nextColumns F K=U) (hmapT : nextColumns U K=T)
    (hmapZ : nextColumns T K=Z)
    (hF22 : F 22=11) (hF23 : F 23=7)
    (hU22 : U 22=3) (hU23 : 15≤U 23 ∧ U 23≤16)
    (hT22 : T 22=8) (hT23 : 10≤T 23 ∧ T 23≤13)
    :
    (F 24=2 ∨ F 24=3 ∨ F 24=4 ∨ F 24=5 ∨ F 24=6 ∨
      F 24=9 ∨ F 24=10 ∨ F 24=11) →
    Z 23≤6 ∧ (Z 23=0 → Z 24=9 ∧ 1≤Z 25) := by
  have hu23 : U 23=15+(F 24+carry F (K-25))/10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 23 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 23 (by omega) hfa.2.2.2.1 hmF
    rw [hmapU,show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hu24 : U 24=F 24%10+(F 24+carry F (K-25))%10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 24 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 24 (by omega) hfa.2.2.2.1 hmF
    rw [hmapU,show K-1-24=K-25 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    have hl : carry F 24=0 := by omega
    simpa only [hl,Nat.add_zero] using he
  have ht23 : T 23=U 23%10+(U 23+(U 24+carry U (K-25))/10)%10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 23 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 23 (by omega) hua.2.2.2.1 hmU
    rw [hmapT,show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    have hl : carry U 23=0 := by omega
    simpa only [hl,Nat.add_zero,b1] using he
  have ht24 : T 24=(U 24+1)%10+(U 24+carry U (K-25))%10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 24 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 24 (by omega) hua.2.2.2.1 hmU
    rw [hmapT,show K-1-24=K-25 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    have hl : carry U 24=1 := by omega
    simpa only [hl] using he
  have hz23 : Z 23=T 23%10+(T 23+(T 24+carry T (K-25))/10)%10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 23 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 23 (by omega) hta.2.2.2.1 hmT
    rw [hmapZ,show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    have hl : carry T 23=0 := by omega
    simpa only [hl,Nat.add_zero,b1] using he
  have hz24 : Z 24=(T 24+1)%10+(T 24+carry T (K-25))%10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 24 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 24 (by omega) hta.2.2.2.1 hmT
    rw [hmapZ,show K-1-24=K-25 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    have hl : carry T 24=1 := by omega
    simpa only [hl] using he
  have hforward : carry T 24=1 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 24 hta (by decide) (by omega)
    simp only [Nat.reduceAdd,Nat.reduceSub] at t1 t2
    omega
  have ha : carry F (K-25)≤1 := by
    have h := (doubleZeroFourPrior% local_carry_window) F K 24 hfa (by decide) (by omega)
    exact h.2.2.2.2.1
  have hb : carry U (K-25)≤1 := by
    have h := (doubleZeroFourPrior% local_carry_window) U K 24 hua (by decide) (by omega)
    exact h.2.2.2.2.1
  have hc : carry T (K-25)≤1 := by
    have h := (doubleZeroFourPrior% local_carry_window) T K 24 hta (by decide) (by omega)
    exact h.2.2.2.2.1
  intro hf
  have htable := broad_first_right_table (F 24)
    (carry F (K-25)) (carry U (K-25)) (carry T (K-25)) hf ha hb hc
  have hbound : Z 23≤6 ∧
      (Z 23=0 → T 24=9 ∧ carry T (K-25)=0 ∧ Z 24=9) := by
    simpa only [←hu23,←hu24,←ht23,←ht24,←hz23,←hz24] using htable
  refine ⟨hbound.1,?_⟩
  intro hz
  obtain ⟨ht,hback,hz24nine⟩ := hbound.2 hz
  have hp := (twentyTwoContactPrior% following_contact_positive) T Z K 24 hta hmT
    (by intro j _hj; exact congrFun hmapZ j) (by omega) ht hforward
    (by simpa only [Nat.reduceAdd] using hback)
  exact ⟨hz24nine,by simpa only [Nat.reduceAdd] using hp⟩

private theorem broad_zero_successor_reverse
    (q F : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hfa : Admissible (L+1) F) (hL : 31<L)
    (hm : carry q L=1) (hmapF : nextColumns q L=F)
    (h23 : q 23=0) (h24 : q 24=9) (h25 : 1≤q 25)
    (hF23 : F 23=9) :
    carry F ((L+1)-23)=1 := by
  have hF24 : F 24=9 ∨ F 24=10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 24 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 24 ha (by omega) (by decide) hm
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF25 : F 24=9 → 10≤F 25 := by
    intro hf24
    have hback : carry q (L-25)=0 := by
      obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
        (doubleZeroFourPrior% local_carry_window) q L 24 ha (by decide) (by omega)
      have he := (eThreeSevenFolded% growing_emission) q L 24 ha (by omega) (by decide) hm
      rw [hmapF] at he
      simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
      omega
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 25 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 25 ha (by omega) (by decide) hm
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hback24 : carry F ((L+1)-24)=1 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F (L+1) 24 hfa (by decide) (by omega)
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2
    rcases hF24 with hf24 | hf24
    · have hp := hF25 hf24
      omega
    · omega
  obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
    (doubleZeroFourPrior% local_carry_window) F (L+1) 23 hfa (by decide) (by omega)
  simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2
  omega

private theorem broad_middle_first_four
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 30<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16) (h4 : q 4=11)
    (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤20 → q j=18)
    (h21 : q 21=16) (h22 : q 22=13) (h23 : q 23=12) (h24 : 6≤q 24 ∧ q 24≤12) :
    ∃ Z : Nat → Nat, iterPairs q L 4=(L+1,Z) ∧ Admissible (L+1) Z ∧
      Z 0=10 ∧ Z 1=5 ∧ Z 13≤13 ∧ Z 14=11 ∧ Z 15=17 ∧
      (∀ j, 16≤j → j≤19 → Z j=18) ∧
      Z 20=17 ∧ Z 21=9 ∧ Z 22=18 ∧ Z 23≤6 ∧
      (Z 23=0 → Z 24=9 ∧ 1≤Z 25) := by
  let K := L+1
  have hmode : carry q L=1 :=
    OverflowNormalizationNine.outer_large_overflow q L ha (by omega)
  have hw : nextWidth q L=K := by
    simp only [nextWidth,hmode,if_neg (show (1:Nat)≠0 by decide),K]
  obtain ⟨F,hmapF⟩ : ∃ F : Nat → Nat, nextColumns q L=F := ⟨_,rfl⟩
  have hfa : Admissible K F := by
    have h := admissible_next q L ha
    rw [hw,hmapF] at h
    exact h
  have hK : 30<K := by dsimp [K]; omega
  have hc1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [h0]
    all_goals decide +kernel
  have hF0 : F 0=1 := by
    have h := next_column_overflow_outer q L ha.1 hmode
    rw [hc1,h0,hmapF] at h
    omega
  have hmodeF : carry F K=0 := outer_small_no_overflow F K hfa (by omega)
  have hwF : nextWidth F K=K := by simp only [nextWidth,hmodeF,if_pos]
  obtain ⟨U,hmapU⟩ : ∃ U : Nat → Nat, nextColumns F K=U := ⟨_,rfl⟩
  have hua : Admissible K U := by
    have h := admissible_next F K hfa
    rw [hwF,hmapU] at h
    exact h
  have hU0 : U 0≤3 := by
    rw [← hmapU]
    exact (fortyExitPrior% nongrowing_small_head) F K 1 hfa hmodeF (by omega) (by decide)
  have hmodeU : carry U K=0 := outer_small_no_overflow U K hua (by omega)
  have hwU : nextWidth U K=K := by simp only [nextWidth,hmodeU,if_pos]
  obtain ⟨T,hmapT⟩ : ∃ T : Nat → Nat, nextColumns U K=T := ⟨_,rfl⟩
  have hta : Admissible K T := by
    have h := admissible_next U K hua
    rw [hwU,hmapT] at h
    exact h
  have hT0 : T 0≤7 := by
    rw [← hmapT]
    exact (fortyExitPrior% nongrowing_small_head) U K 3 hua hmodeU hU0 (by decide)
  have hmodeT : carry T K=0 := outer_small_no_overflow T K hta (by omega)
  have hwT : nextWidth T K=K := by simp only [nextWidth,hmodeT,if_pos]
  obtain ⟨Z,hmapZ⟩ : ∃ Z : Nat → Nat, nextColumns T K=Z := ⟨_,rfl⟩
  have hza : Admissible K Z := by
    have h := admissible_next T K hta
    rw [hwT,hmapZ] at h
    exact h
  have h14 : q 14=18 := hblock 14 (by decide) (by decide)
  have h15 : q 15=18 := hblock 15 (by decide) (by decide)
  have h16 : q 16=18 := hblock 16 (by decide) (by decide)
  have h17 : q 17=18 := hblock 17 (by decide) (by decide)
  have h18 : q 18=18 := hblock 18 (by decide) (by decide)
  have h19 : q 19=18 := hblock 19 (by decide) (by decide)
  have h20 : q 20=18 := hblock 20 (by decide) (by decide)
  have hF1 : F 1=5 := by
    have z0 : carry q 0=0 := rfl
    have l0 := carry_bounded q L ha.2.2.1 0 (by omega)
    have l1 := carry_bounded q L ha.2.2.1 1 (by omega)
    have t1 : carry q 1=(q 0+carry q 0)/10 := rfl
    have r1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
    have r2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
    have r3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
    have r4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
    have b1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
    rw [show L-1-1=L-2 by omega] at b1
    have b2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
    rw [show L-1-2=L-3 by omega] at b2
    have b3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
    rw [show L-1-3=L-4 by omega] at b3
    have he := (eThreeSevenFolded% growing_emission) q L 1 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceSub,SevenColumn.lowDigit] at he
    omega
  have hF2 : F 2=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 2 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 2 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF3 : F 3=12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 3 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 3 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF4 : F 4=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 4 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 4 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF13 : F 13=10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 13 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 13 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF14 : F 14=15 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 14 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 14 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF15 : F 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 15 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 15 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF16 : F 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 16 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 16 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF17 : F 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 17 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 17 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF18 : F 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 18 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 18 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF19 : F 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 19 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 19 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF20 : F 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 20 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 20 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF21 : F 21=16 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 21 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 21 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF22 : F 22=11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 22 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 22 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF23 : F 23=7 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 23 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 23 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU13 : 1≤U 13 ∧ U 13≤2 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 13 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 13 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-13=K-14 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hU14 : U 14=12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 14 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 14 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-14=K-15 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU15 : U 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 15 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 15 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU16 : U 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 16 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 16 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU17 : U 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 17 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 17 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU18 : U 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 18 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 18 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU19 : U 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 19 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 19 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU20 : U 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 20 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 20 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU21 : U 21=14 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 21 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 21 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU22 : U 22=3 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 22 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 22 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU23 : 15≤U 23 ∧ U 23≤16 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 23 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 23 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hT13 : 3≤T 13 ∧ T 13≤6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 13 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 13 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-13=K-14 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hT14 : T 14=5 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 14 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 14 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-14=K-15 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT15 : T 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 15 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 15 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT16 : T 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 16 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 16 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT17 : T 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 17 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 17 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT18 : T 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 18 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 18 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT19 : T 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 19 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 19 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT20 : T 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 20 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 20 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT21 : T 21=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 21 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 21 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT22 : T 22=8 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 22 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 22 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT23 : 10≤T 23 ∧ T 23≤13 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 23 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 23 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hZ13 : Z 13≤13 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 13 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 13 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-13=K-14 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ14 : Z 14=11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 14 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 14 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-14=K-15 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ15 : Z 15=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 15 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 15 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ16 : Z 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 16 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 16 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ17 : Z 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 17 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 17 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ18 : Z 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 18 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 18 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ19 : Z 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 19 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 19 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ20 : Z 20=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 20 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 20 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ21 : Z 21=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 21 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 21 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ22 : Z 22=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 22 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 22 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF24 : F 24=2 ∨ F 24=3 ∨ F 24=4 ∨ F 24=5 ∨ F 24=6 ∨
      F 24=9 ∨ F 24=10 ∨ F 24=11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 24 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 24 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    have hl : carry q 24=1 := by omega
    have hf : F 24=(q 24+1)%10+(12+(q 24+carry q (L-25))/10)%10 := by
      simpa only [hl,h23,b0] using he
    rw [hf]
    exact broad_growing_right_cases (q 24) (carry q (L-25)) h24 r1
  have hright := broad_first_right_boundary F U T Z K hfa hua hta hK
    hmodeF hmodeU hmodeT hmapU hmapT hmapZ hF22 hF23 hU22 hU23 hT22 hT23 hF24
  have hFone : iterPairs F K 1=(K,U) := by
    change (nextWidth F K,nextColumns F K)=(K,U)
    rw [hwF,hmapU]
  have hFtwo : iterPairs F K 2=(K,T) := by
    change (nextWidth (iterPairs F K 1).2 (iterPairs F K 1).1,
      nextColumns (iterPairs F K 1).2 (iterPairs F K 1).1)=(K,T)
    rw [hFone]
    change (nextWidth U K,nextColumns U K)=(K,T)
    rw [hwU,hmapT]
  have hFthree : iterPairs F K 3=(K,Z) := by
    change (nextWidth (iterPairs F K 2).2 (iterPairs F K 2).1,
      nextColumns (iterPairs F K 2).2 (iterPairs F K 2).1)=(K,Z)
    rw [hFtwo]
    change (nextWidth T K,nextColumns T K)=(K,Z)
    rw [hwT,hmapZ]
  have hqone : iterPairs q L 1=(K,F) := by
    change (nextWidth q L,nextColumns q L)=(K,F)
    rw [hw,hmapF]
  have hfour : iterPairs q L 4=(K,Z) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hqone
    exact ((doubleZeroFuturePrior% iterPairs_add) q L 1 3).symm.trans (h.trans hFthree)
  have hZ0 : Z 0=10 := by
    have h := ((thirtyFourPrior% three_nongrowing_front) F K hfa
      (by omega) hF0 hF1 hF2 hF3).2
    simpa only [hFthree] using h
  have hZ1 : Z 1=5 := by
    have h := ((twentySixPrior% three_nongrowing_second) F K hfa
      (by omega) hF0 hF1 hF2 hF3 hF4).2
    simpa only [hFthree] using h
  refine ⟨Z,hfour,hza,hZ0,hZ1,hZ13,hZ14,hZ15,?_,hZ20,hZ21,hZ22,hright.1,hright.2⟩
  intro j hj hk
  have cases : j=16 ∨ j=17 ∨ j=18 ∨ j=19 := by omega
  rcases cases with h | h | h | h <;> subst j <;> assumption


private theorem broad_middle_second_four
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 31<L)
    (h0 : q 0=10) (h1 : q 1=5) (h13 : q 13≤13)
    (h14 : q 14=11) (h15 : q 15=17)
    (hblock : ∀ j, 16≤j → j≤19 → q j=18)
    (h20 : q 20=17) (h21 : q 21=9) (h22 : q 22=18) (h23 : q 23≤6)
    (hzero : q 23=0 → q 24=9 ∧ 1≤q 25) :
    ∃ Z : Nat → Nat, iterPairs q L 4=(L+1,Z) ∧ Admissible (L+1) Z ∧
      Z 0=10 ∧ (7≤Z 15 ∧ Z 15≤11) ∧ Z 16=7 ∧
      (∀ j, 17≤j → j≤19 → Z j=18) ∧ Z 20=6 ∧ 15≤Z 21 := by
  let K := L+1
  have hmode : carry q L=1 :=
    OverflowNormalizationNine.outer_large_overflow q L ha (by omega)
  have hw : nextWidth q L=K := by
    simp only [nextWidth,hmode,if_neg (show (1:Nat)≠0 by decide),K]
  obtain ⟨F,hmapF⟩ : ∃ F : Nat → Nat, nextColumns q L=F := ⟨_,rfl⟩
  have hfa : Admissible K F := by
    have h := admissible_next q L ha
    rw [hw,hmapF] at h
    exact h
  have hK : 30<K := by dsimp [K]; omega
  have hc1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [h0]
    all_goals decide +kernel
  have hF0 : F 0=1 := by
    have h := next_column_overflow_outer q L ha.1 hmode
    rw [hc1,h0,hmapF] at h
    omega
  have hmodeF : carry F K=0 := outer_small_no_overflow F K hfa (by omega)
  have hwF : nextWidth F K=K := by simp only [nextWidth,hmodeF,if_pos]
  obtain ⟨U,hmapU⟩ : ∃ U : Nat → Nat, nextColumns F K=U := ⟨_,rfl⟩
  have hua : Admissible K U := by
    have h := admissible_next F K hfa
    rw [hwF,hmapU] at h
    exact h
  have hU0 : U 0≤3 := by
    rw [← hmapU]
    exact (fortyExitPrior% nongrowing_small_head) F K 1 hfa hmodeF (by omega) (by decide)
  have hmodeU : carry U K=0 := outer_small_no_overflow U K hua (by omega)
  have hwU : nextWidth U K=K := by simp only [nextWidth,hmodeU,if_pos]
  obtain ⟨T,hmapT⟩ : ∃ T : Nat → Nat, nextColumns U K=T := ⟨_,rfl⟩
  have hta : Admissible K T := by
    have h := admissible_next U K hua
    rw [hwU,hmapT] at h
    exact h
  have hT0 : T 0≤7 := by
    rw [← hmapT]
    exact (fortyExitPrior% nongrowing_small_head) U K 3 hua hmodeU hU0 (by decide)
  have hmodeT : carry T K=0 := outer_small_no_overflow T K hta (by omega)
  have hwT : nextWidth T K=K := by simp only [nextWidth,hmodeT,if_pos]
  obtain ⟨Z,hmapZ⟩ : ∃ Z : Nat → Nat, nextColumns T K=Z := ⟨_,rfl⟩
  have hza : Admissible K Z := by
    have h := admissible_next T K hta
    rw [hwT,hmapZ] at h
    exact h
  have h16 : q 16=18 := hblock 16 (by decide) (by decide)
  have h17 : q 17=18 := hblock 17 (by decide) (by decide)
  have h18 : q 18=18 := hblock 18 (by decide) (by decide)
  have h19 : q 19=18 := hblock 19 (by decide) (by decide)
  have hF1 : F 1=6 := by
    have z0 : carry q 0=0 := rfl
    have l0 := carry_bounded q L ha.2.2.1 0 (by omega)
    have l1 := carry_bounded q L ha.2.2.1 1 (by omega)
    have t1 : carry q 1=(q 0+carry q 0)/10 := rfl
    have r1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
    have r2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
    have r3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
    have r4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
    have b1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
    rw [show L-1-1=L-2 by omega] at b1
    have b2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
    rw [show L-1-2=L-3 by omega] at b2
    have b3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
    rw [show L-1-3=L-4 by omega] at b3
    have he := (eThreeSevenFolded% growing_emission) q L 1 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceSub,SevenColumn.lowDigit] at he
    omega
  have hF14 : F 14≤10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 14 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 14 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    have hr14 : carry q (L-14)=1 := by omega
    rw [h14,hr14] at he
    by_cases h13small : q 13≤8
    · have hf14 : carry q 14=0 := by omega
      rw [hf14] at he
      omega
    · by_cases h13nine : q 13=9
      · rw [h13nine] at he
        omega
      · have hf14 : carry q 14=1 := by omega
        rw [hf14] at he
        omega
  have hF15 : F 15=10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 15 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 15 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF16 : F 16=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 16 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 16 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF17 : F 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 17 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 17 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF18 : F 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 18 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 18 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF19 : F 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 19 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 19 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF20 : F 20=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 20 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 20 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF21 : F 21=8 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 21 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 21 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF22 : F 22=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 22 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 22 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF23 : F 23=9+q 23 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 23 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 23 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hbackF23 : carry F (K-23)=1 := by
    by_cases hz : q 23=0
    · obtain ⟨hq24,hq25⟩ := hzero hz
      exact broad_zero_successor_reverse q F L ha hfa hL hmode hmapF
        hz hq24 hq25 (by omega)
    · obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
        (doubleZeroFourPrior% local_carry_window) F K 23 hfa (by decide) (by omega)
      simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2
      have hp : 10≤F 23 := by omega
      omega
  have hU15 : 1≤U 15 ∧ U 15≤2 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 15 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 15 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hU16 : U 16=16 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 16 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 16 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU17 : U 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 17 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 17 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU18 : U 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 18 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 18 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU19 : U 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 19 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 19 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU20 : U 20=15 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 20 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 20 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU21 : U 21=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 21 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 21 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU22 : U 22=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 22 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 22 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU14when : U 15=2 → U 14≤2 := by
    intro hu15
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 14 hfa (by decide) (by omega)
    have t15 : carry F 15=(F 14+carry F 14)/10 := rfl
    have he14 := folded_emission_no_overflow F K 14 (by omega) hfa.2.2.2.1 hmodeF
    have he15 := folded_emission_no_overflow F K 15 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he14 he15
    rw [show K-1-14=K-15 by omega] at he14
    rw [show K-1-15=K-16 by omega] at he15
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2
    omega
  have hT15 : 3≤T 15 ∧ T 15≤6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 15 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 15 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hT16 : T 16=13 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 16 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 16 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT17 : T 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 17 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 17 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT18 : T 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 18 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 18 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT19 : T 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 19 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 19 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT20 : T 20=12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 20 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 20 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT21 : 17≤T 21 ∧ T 21≤18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 21 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 21 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hT15one : U 15=1 → T 15≤4 := by
    intro hu15
    have hT15 : T 15≤4 := by
      obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
        (doubleZeroFourPrior% local_carry_window) U K 15 hua (by decide) (by omega)
      have he := folded_emission_no_overflow U K 15 (by omega) hua.2.2.2.1 hmodeU
      rw [hmapT] at he
      rw [show K-1-15=K-16 by omega] at he
      simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
      omega
    exact hT15
  have hT15two : U 15=2 → T 15=5 ∧ T 14≤5 := by
    intro hu15
    have hu14 := hU14when hu15
    have hT15 : T 15=5 := by
      obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
        (doubleZeroFourPrior% local_carry_window) U K 15 hua (by decide) (by omega)
      have he := folded_emission_no_overflow U K 15 (by omega) hua.2.2.2.1 hmodeU
      rw [hmapT] at he
      rw [show K-1-15=K-16 by omega] at he
      simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
      omega
    have hT14 : T 14≤5 := by
      obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
        (doubleZeroFourPrior% local_carry_window) U K 14 hua (by decide) (by omega)
      have he := folded_emission_no_overflow U K 14 (by omega) hua.2.2.2.1 hmodeU
      rw [hmapT] at he
      rw [show K-1-14=K-15 by omega] at he
      simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
      omega
    exact ⟨hT15,hT14⟩
  have hZ15 : 7≤Z 15 ∧ Z 15≤11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 15 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 15 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2
    by_cases hu15 : U 15=1
    · have ht15 := hT15one hu15
      constructor <;> omega
    · have hu2 : U 15=2 := by omega
      obtain ⟨ht15,ht14⟩ := hT15two hu2
      constructor <;> omega
  have hZ16 : Z 16=7 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 16 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 16 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ17 : Z 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 17 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 17 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ18 : Z 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 18 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 18 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ19 : Z 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 19 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 19 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ20 : Z 20=6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 20 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 20 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ21 : 15≤Z 21 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 21 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 21 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hFone : iterPairs F K 1=(K,U) := by
    change (nextWidth F K,nextColumns F K)=(K,U)
    rw [hwF,hmapU]
  have hFtwo : iterPairs F K 2=(K,T) := by
    change (nextWidth (iterPairs F K 1).2 (iterPairs F K 1).1,
      nextColumns (iterPairs F K 1).2 (iterPairs F K 1).1)=(K,T)
    rw [hFone]
    change (nextWidth U K,nextColumns U K)=(K,T)
    rw [hwU,hmapT]
  have hFthree : iterPairs F K 3=(K,Z) := by
    change (nextWidth (iterPairs F K 2).2 (iterPairs F K 2).1,
      nextColumns (iterPairs F K 2).2 (iterPairs F K 2).1)=(K,Z)
    rw [hFtwo]
    change (nextWidth T K,nextColumns T K)=(K,Z)
    rw [hwT,hmapZ]
  have hqone : iterPairs q L 1=(K,F) := by
    change (nextWidth q L,nextColumns q L)=(K,F)
    rw [hw,hmapF]
  have hfour : iterPairs q L 4=(K,Z) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hqone
    exact ((doubleZeroFuturePrior% iterPairs_add) q L 1 3).symm.trans (h.trans hFthree)
  have hZ0 : Z 0=10 := by
    have h := ((twentySixPrior% one_six_three_head) F K hfa (by omega) hF0 hF1).2
    simpa only [hFthree] using h
  refine ⟨Z,hfour,hza,hZ0,hZ15,hZ16,?_,hZ20,hZ21⟩
  intro j hj hk
  have cases : j=17 ∨ j=18 ∨ j=19 := by omega
  rcases cases with h | h | h <;> subst j <;> assumption


theorem double_zero_broad_middle_eight
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 30<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16) (h4 : q 4=11)
    (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤20 → q j=18)
    (h21 : q 21=16) (h22 : q 22=13) (h23 : q 23=12) (h24 : 6≤q 24 ∧ q 24≤12) :
    ∃ X : Nat → Nat, iterPairs q L 8=(L+2,X) ∧ Admissible (L+2) X ∧
      X 0=10 ∧ (7≤X 15 ∧ X 15≤11) ∧ X 16=7 ∧
      (∀ j, 17≤j → j≤19 → X j=18) ∧ X 20=6 ∧ 15≤X 21 := by
  obtain ⟨Z,hZiter,hza,hZ0,hZ1,hZ13,hZ14,hZ15,hZblock,hZ20,hZ21,hZ22,hZ23,hZzero⟩ :=
    broad_middle_first_four q L ha hL h0 h1 h2 h3 h4 h12 h13 hblock h21 h22 h23 h24
  obtain ⟨X,hXiter,hxa,hX0,hX15,hX16,hXblock,hX20,hX21⟩ :=
    broad_middle_second_four Z (L+1) hza (by omega)
      hZ0 hZ1 hZ13 hZ14 hZ15 hZblock hZ20 hZ21 hZ22 hZ23 hZzero
  have hadd : (L+1)+1=L+2 := by omega
  rw [hadd] at hXiter hxa
  have he := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 4) hZiter
  have h8 : iterPairs q L 8=(L+2,X) :=
    ((doubleZeroFuturePrior% iterPairs_add) q L 4 4).symm.trans (he.trans hXiter)
  exact ⟨X,h8,hxa,hX0,hX15,hX16,hXblock,hX20,hX21⟩

#print axioms Actual196OriginalDoubleZeroBroadMiddleEight.double_zero_broad_middle_eight

end Actual196OriginalDoubleZeroBroadMiddleEight
