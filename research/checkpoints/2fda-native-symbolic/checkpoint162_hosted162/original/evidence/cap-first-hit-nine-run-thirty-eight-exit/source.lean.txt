import Lean
import P196.CapActualFirstHitNineRunFortyExitObstruction

/-! The retained original k=38 exit is excluded through the same actual successor maps.
The exact low prefix forces an additional growing step. All previous histories,
original witnesses, complete maps and the original GrowingLow join remain. -/
namespace CapActualFirstHitNineRunThirtyEightExitObstruction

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

macro "thirtyEightFortyPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunFortyExitObstruction
    (`CapActualFirstHitNineRunFortyExitObstruction ++ n.getId)))

macro "thirtyEightWordPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196OneGrowthFirstHitWord
    (`Actual196OneGrowthFirstHitWord ++ n.getId)))

private theorem reverse_small_cell
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : i<L) (hsmall : q i≤8) : carry q (L-i)=0 := by
  have hs := ha.2.2.2.1 i hi
  have hmirror : q (L-1-i)≤8 := by rw [← hs]; exact hsmall
  have hc := (thirtyEightFortyPrior% small_forward_carry) q L (L-1-i) ha
    (by omega) hmirror
  have hindex : (L-1-i)+1=L-i := by omega
  rw [hindex] at hc
  exact hc

private theorem reverse_high_cell
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : i<L) (hhigh : 10≤q i) : carry q (L-i)=1 := by
  have hs := ha.2.2.2.1 i hi
  have hmirror : 10≤q (L-1-i) := by rw [← hs]; exact hhigh
  have hc := (fortyExitPrior% high_forward_carry) q L (L-1-i) ha
    (by omega) hmirror
  have hindex : (L-1-i)+1=L-i := by omega
  rw [hindex] at hc
  exact hc

private theorem same_successor_thirtyeight_seed
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 38<V) (h11 : C 11=10)
    (hblock : ∀ i, 12≤i → i<38 → C i=18) :
    S 0=10 ∧ S 13=15 ∧ (∀ i, 14≤i → i≤34 → S i=18) := by
  have hB : ∀ i, 12≤i → i≤36 → B i=18 := by
    intro i hi hi38
    rw [← frame.map_CB i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) C V i frame.admissible_C
      frame.mode_C (by omega) (by omega)
    · by_cases hi12 : i=12
      · subst i
        simpa only [Nat.reduceSub,h11] using (show (10:Nat)≤10 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · rw [hblock (i+1) (by omega) (by omega)]
      decide
  have hB11 : B 11≤2 := by
    have hl := carry_bounded C V frame.admissible_C.2.2.1 11 (by omega)
    have hr := carry_bounded C V frame.admissible_C.2.2.1 (V-1-11) (by omega)
    have he := folded_emission_no_overflow C V 11 (by omega)
      frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 11 (by omega),h11] at he
    have hlmod : (10+carry C 11)%10=carry C 11 := by omega
    have hrmod : (10+carry C (V-1-11))%10=carry C (V-1-11) := by omega
    rw [hlmod,hrmod] at he
    omega
  have hD : ∀ i, 13≤i → i≤35 → D i=18 := by
    intro i hi hi37
    rw [← frame.map_BD i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) B V i frame.admissible_B
      frame.mode_B (by omega) (by omega)
    · rw [hB (i-1) (by omega) (by omega)]
      decide
    · exact hB i (by omega) (by omega)
    · rw [hB (i+1) (by omega) (by omega)]
      decide
  have hD11 : D 11≤6 := by
    have hl := carry_bounded B V frame.admissible_B.2.2.1 11 (by omega)
    have hr := carry_bounded B V frame.admissible_B.2.2.1 (V-1-11) (by omega)
    have he := folded_emission_no_overflow B V 11 (by omega)
      frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 11 (by omega)] at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hD12 : D 12=17 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) B V 12 frame.admissible_B
      frame.mode_B (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show B 11≤8 by omega))
      (by rw [hB 13 (by decide) (by decide)]; decide)
    rw [frame.map_BD 12 (by omega),hB 12 (by decide) (by decide)] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR12 : R 12=15 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) D V 12 frame.admissible_D
      frame.mode_D (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show D 11≤8 by omega))
      (by rw [hD 13 (by decide) (by decide)]; decide)
    rw [frame.map_DR 12 (by omega),hD12] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR : ∀ i, 13≤i → i≤34 → R i=18 := by
    intro i hi hi36
    rw [← frame.map_DR i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) D V i frame.admissible_D
      frame.mode_D (by omega) (by omega)
    · by_cases hi13 : i=13
      · subst i
        simpa only [Nat.reduceSub,hD12] using (show (10:Nat)≤17 by decide)
      · rw [hD (i-1) (by omega) (by omega)]
        decide
    · exact hD i hi (by omega)
    · rw [hD (i+1) (by omega) (by omega)]
      decide
  have hR0 : R 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) frame.prefix_R
  have hR1 : carry R 1=0 := by
    change (R 0+0)/10=0
    rw [hR0]
    all_goals decide +kernel
  have hS0 : S 0=10 := by
    have he := next_column_overflow_outer R V frame.admissible_R.1 frame.mode_R
    rw [frame.map_RS 0 (by have hw := frame.width_RS; omega),hR1,hR0] at he
    omega
  refine ⟨hS0,?_,?_⟩
  · have hright : R (12+1)≠9 := by
      simpa only [Nat.reduceAdd,hR 13 (by decide) (by decide)]
        using (show (18:Nat)≠9 by decide)
    have he := ordinary_adjacent_emission R V 12 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR12]; decide) hright
    rw [frame.map_RS (12+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR12,hR 13 (by decide) (by decide),
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  · intro i hi hi36
    have hindex : (i-1)+1=i := by omega
    have hprev : R (i-1)=18 := hR (i-1) (by omega) (by omega)
    have hhere : R i=18 := hR i (by omega) hi36
    have he := ordinary_adjacent_emission R V (i-1) frame.admissible_R frame.mode_R
      (by omega) (by rw [hprev]; decide)
      (by rw [hindex,hhere]; decide)
    rw [hindex,frame.map_RS i (by have hw := frame.width_RS; omega),
      hprev,hhere] at he
    simpa only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using he


private theorem same_successor_front
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S) :
    S 1=4 ∧ S 2=14 ∧ S 3=16 := by
  have hV := frame.width
  have hW := frame.width_RS
  have hR0 : R 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) frame.prefix_R
  have hR1 : R 1=14 := congrArg (fun xs : List Nat => xs.getD 1 0) frame.prefix_R
  have hR2 : R 2=18 := congrArg (fun xs : List Nat => xs.getD 2 0) frame.prefix_R
  have hR3 : R 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) frame.prefix_R
  have hlow : carry R 1=0 := by
    change (R 0+0)/10=0
    rw [hR0]
    all_goals decide +kernel
  have hreverse : carry R (V-1)=1 :=
    reverse_high_cell R V 1 frame.admissible_R (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · have he := (thirtyEightWordPrior% adjacent_residues) R V 1
      frame.admissible_R.2.2.2.1 frame.mode_R (by decide) (by omega)
    rw [frame.map_RS 1 (by omega)] at he
    simpa only [Nat.reduceSub,hR1,hlow,hR0,hreverse,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using he
  · have he := ordinary_adjacent_emission R V 1 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR1]; decide)
      (by simpa only [Nat.reduceAdd,hR2] using (show (18:Nat)≠9 by decide))
    rw [frame.map_RS (1+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hR1,hR2,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  · have he := ordinary_adjacent_emission R V 2 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR2]; decide)
      (by simpa only [Nat.reduceAdd,hR3] using (show (16:Nat)≠9 by decide))
    rw [frame.map_RS (2+1) (by omega)] at he
    simpa only [Nat.reduceAdd,hR2,hR3,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he

private theorem three_nongrowing_front
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 4<L)
    (hq0 : q 0=1) (hq1 : q 1=5) (hq2 : q 2=9) (hq3 : q 3=12) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 0=10 := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  let p := nextColumns q L
  have hp : Admissible L p := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hql1 : carry q 1=0 :=
    (thirtyEightFortyPrior% small_forward_carry) q L 0 ha (by omega) (by omega)
  have hql2 : carry q 2=0 :=
    (thirtyEightFortyPrior% small_forward_carry) q L 1 ha (by omega) (by omega)
  have hql3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [hq2,hql2]
    all_goals decide +kernel
  have hqr1 : carry q (L-1)=0 := reverse_small_cell q L 1 ha (by omega) (by omega)
  have hqr3 : carry q (L-3)=1 := reverse_high_cell q L 3 ha (by omega) (by omega)
  have hqr2 : carry q (L-2)=1 := by
    have h := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
    simp only [Nat.sub_sub,Nat.reduceAdd] at h
    rw [hq2,hqr3] at h
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h
  have hp0 : p 0=2 := by
    have h := folded_emission_no_overflow q L 0 (by omega) ha.2.2.2.1 hmode0
    change p 0=(q 0+0)%10+(q 0+carry q (L-1))%10 at h
    rw [hq0,hqr1] at h
    simpa only [Nat.reduceAdd,Nat.reduceMod] using h
  have hp1 : p 1=11 := by
    have h := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hmode0
    simp only [Nat.sub_sub,Nat.reduceAdd] at h
    change p 1=(q 1+carry q 1)%10+(q 1+carry q (L-2))%10 at h
    rw [hq1,hql1,hqr2] at h
    simpa only [Nat.reduceAdd,Nat.reduceMod] using h
  have hp2 : p 2=9 := by
    have h := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hmode0
    simp only [Nat.sub_sub,Nat.reduceAdd] at h
    change p 2=(q 2+carry q 2)%10+(q 2+carry q (L-3))%10 at h
    rw [hq2,hql2,hqr3] at h
    simpa only [Nat.reduceAdd,Nat.reduceMod] using h
  have hp3 : p 3≤5 := by
    have hb := carry_bounded q L ha.2.2.1 (L-4) (by omega)
    have h := folded_emission_no_overflow q L 3 (by omega) ha.2.2.2.1 hmode0
    simp only [Nat.sub_sub,Nat.reduceAdd] at h
    change p 3=(q 3+carry q 3)%10+(q 3+carry q (L-4))%10 at h
    rw [hq3,hql3] at h
    have hm : (12+carry q (L-4))%10=2+carry q (L-4) := by omega
    rw [hm] at h
    simp only [Nat.reduceAdd,Nat.reduceMod] at h
    omega
  have hmode1 : carry p L=0 := outer_small_no_overflow p L hp (by omega)
  have hw1 : nextWidth p L=L := by simp only [nextWidth,hmode1,if_pos]
  let r := nextColumns p L
  have hr : Admissible L r := by
    have h := admissible_next p L hp
    rw [hw1] at h
    exact h
  have hpl1 : carry p 1=0 :=
    (thirtyEightFortyPrior% small_forward_carry) p L 0 hp (by omega) (by omega)
  have hpr1 : carry p (L-1)=1 := reverse_high_cell p L 1 hp (by omega) (by omega)
  have hpr3 : carry p (L-3)=0 := reverse_small_cell p L 3 hp (by omega) (by omega)
  have hpr2 : carry p (L-2)=0 := by
    have h := (folded_carry_transition p L 2 (by omega) hp.2.2.2.1).2
    simp only [Nat.sub_sub,Nat.reduceAdd] at h
    rw [hp2,hpr3] at h
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h
  have hr0 : r 0=5 := by
    have h := folded_emission_no_overflow p L 0 (by omega) hp.2.2.2.1 hmode1
    change r 0=(p 0+0)%10+(p 0+carry p (L-1))%10 at h
    rw [hp0,hpr1] at h
    simpa only [Nat.reduceAdd,Nat.reduceMod] using h
  have hr1 : r 1=2 := by
    have h := folded_emission_no_overflow p L 1 (by omega) hp.2.2.2.1 hmode1
    simp only [Nat.sub_sub,Nat.reduceAdd] at h
    change r 1=(p 1+carry p 1)%10+(p 1+carry p (L-2))%10 at h
    rw [hp1,hpl1,hpr2] at h
    simpa only [Nat.reduceAdd,Nat.reduceMod] using h
  have hmode2 : carry r L=0 := outer_small_no_overflow r L hr (by omega)
  have hw2 : nextWidth r L=L := by simp only [nextWidth,hmode2,if_pos]
  let z := nextColumns r L
  have hrr1 : carry r (L-1)=0 := reverse_small_cell r L 1 hr (by omega) (by omega)
  have hz0 : z 0=10 := by
    have h := folded_emission_no_overflow r L 0 (by omega) hr.2.2.2.1 hmode2
    change z 0=(r 0+0)%10+(r 0+carry r (L-1))%10 at h
    rw [hr0,hrr1] at h
    simpa only [Nat.reduceAdd,Nat.reduceMod] using h
  have hi1 : iterPairs q L 1=(L,p) := by
    change (nextWidth q L,nextColumns q L)=(L,p)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,r) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,r)
    rw [hi1]
    change (nextWidth p L,r)=(L,r)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,z) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,z)
    rw [hi2]
    change (nextWidth r L,z)=(L,z)
    rw [hw2]
  rw [hi3]
  exact ⟨rfl,hz0⟩

private theorem first_boundary_three_nongrowing
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 34<L) (hhead : q 0=1) (h14 : q 14=15)
    (hblock : ∀ i, 15≤i → i≤34 → q i=18) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 15=17 ∧
    (∀ i, 16≤i → i≤31 → (iterPairs q L 3).2 i=18) := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  let q1 := nextColumns q L
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hhead1 : q1 0≤3 :=
    (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  let q2 := nextColumns q1 L
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1] at h
    exact h
  have hhead2 : q2 0≤7 :=
    (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  let q3 := nextColumns q2 L
  have hblock1 : ∀ i, 15≤i → i≤33 → q1 i=18 := by
    intro i hi hi35
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L i ha hmode0
      (by omega) (by omega)
    · by_cases hi15 : i=15
      · subst i
        simpa only [Nat.reduceSub,h14] using (show (10:Nat)≤15 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · rw [hblock (i+1) (by omega) (by omega)]
      decide
  have hlarge1 : 10≤q1 14 :=
    (thirtyEightFortyPrior% nongrowing_fifteen_large) q L 14 ha hmode0 (by omega) h14
  have hupper1 : q1 14≤12 := by
    have hl := carry_bounded q L ha.2.2.1 14 (by omega)
    have hr := carry_bounded q L ha.2.2.1 (L-1-14) (by omega)
    have he := folded_emission_no_overflow q L 14 (by omega) ha.2.2.2.1 hmode0
    change q1 14=(q 14+carry q 14)%10+(q 14+carry q (L-1-14))%10 at he
    rw [h14] at he
    have hlmod : (15+carry q 14)%10=5+carry q 14 := by omega
    have hrmod : (15+carry q (L-1-14))%10=5+carry q (L-1-14) := by omega
    rw [hlmod,hrmod] at he
    omega
  have hsmall2 : q2 14≤6 := by
    have hl := carry_bounded q1 L ha1.2.2.1 14 (by omega)
    have hr := carry_bounded q1 L ha1.2.2.1 (L-1-14) (by omega)
    have he := folded_emission_no_overflow q1 L 14 (by omega) ha1.2.2.2.1 hmode1
    change q2 14=(q1 14+carry q1 14)%10+(q1 14+carry q1 (L-1-14))%10 at he
    have hlmod : (q1 14+carry q1 14)%10=q1 14-10+carry q1 14 := by omega
    have hrmod : (q1 14+carry q1 (L-1-14))%10=q1 14-10+carry q1 (L-1-14) := by omega
    rw [hlmod,hrmod] at he
    omega
  have hblock2 : ∀ i, 15≤i → i≤32 → q2 i=18 := by
    intro i hi hi34
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L i ha1 hmode1
      (by omega) (by omega)
    · by_cases hi15 : i=15
      · subst i
        simpa only [Nat.reduceSub] using hlarge1
      · rw [hblock1 (i-1) (by omega) (by omega)]
        decide
    · exact hblock1 i hi (by omega)
    · rw [hblock1 (i+1) (by omega) (by omega)]
      decide
  have hblock3 : ∀ i, 16≤i → i≤31 → q3 i=18 := by
    intro i hi hi33
    apply (fortyExitPrior% nongrowing_eighteen_cell) q2 L i ha2 hmode2
      (by omega) (by omega)
    · rw [hblock2 (i-1) (by omega) (by omega)]
      decide
    · exact hblock2 i (by omega) (by omega)
    · rw [hblock2 (i+1) (by omega) (by omega)]
      decide
  have hseventeen : q3 15=17 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) q2 L 15 ha2 hmode2
      (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show q2 14≤8 by omega))
      (by rw [hblock2 16 (by decide) (by decide)]; decide)
    change q3 15=q2 15%10+(q2 15+1)%10 at he
    rw [hblock2 15 (by decide) (by decide)] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,q2)=(L,q2)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,q3)=(L,q3)
    rw [hw2]
  rw [hi3]
  exact ⟨rfl,hseventeen,hblock3⟩

private theorem second_boundary_three_nongrowing
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 31<L) (hhead : q 0=1) (h16 : q 16=17)
    (hblock : ∀ i, 17≤i → i≤31 → q i=18) :
    (iterPairs q L 3).1=L ∧
    (∀ i, 17≤i → i≤28 → (iterPairs q L 3).2 i=18) := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  let q1 := nextColumns q L
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hhead1 : q1 0≤3 :=
    (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  let q2 := nextColumns q1 L
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1] at h
    exact h
  have hhead2 : q2 0≤7 :=
    (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  let q3 := nextColumns q2 L
  have hblock1 : ∀ i, 17≤i → i≤30 → q1 i=18 := by
    intro i hi hi30
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L i ha hmode0
      (by omega) (by omega)
    · by_cases hi17 : i=17
      · subst i
        simpa only [Nat.reduceSub,h16] using (show (10:Nat)≤17 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · rw [hblock (i+1) (by omega) (by omega)]
      decide
  have hr17 : carry q (L-17)=1 := reverse_high_cell q L 17 ha
    (by omega) (by rw [hblock 17 (by decide) (by decide)]; decide)
  have hfirst16 : 15≤q1 16 ∧ q1 16≤16 := by
    have hl := carry_bounded q L ha.2.2.1 16 (by omega)
    have he := folded_emission_no_overflow q L 16 (by omega) ha.2.2.2.1 hmode0
    simp only [Nat.sub_sub,Nat.reduceAdd] at he
    change q1 16=(q 16+carry q 16)%10+(q 16+carry q (L-17))%10 at he
    rw [h16,hr17] at he
    have hlmod : (17+carry q 16)%10=7+carry q 16 := by omega
    rw [hlmod] at he
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have hlarge1 : 10≤q1 16 := by omega
  have hlarge2 : 10≤q2 16 := by
    have hl := carry_bounded q1 L ha1.2.2.1 16 (by omega)
    have hr := carry_bounded q1 L ha1.2.2.1 (L-1-16) (by omega)
    have he := folded_emission_no_overflow q1 L 16 (by omega) ha1.2.2.2.1 hmode1
    change q2 16=(q1 16+carry q1 16)%10+(q1 16+carry q1 (L-1-16))%10 at he
    have hlmod : (q1 16+carry q1 16)%10=q1 16-10+carry q1 16 := by omega
    have hrmod : (q1 16+carry q1 (L-1-16))%10=q1 16-10+carry q1 (L-1-16) := by omega
    rw [hlmod,hrmod] at he
    omega
  have hblock2 : ∀ i, 17≤i → i≤29 → q2 i=18 := by
    intro i hi hi29
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L i ha1 hmode1
      (by omega) (by omega)
    · by_cases hi17 : i=17
      · subst i
        simpa only [Nat.reduceSub] using hlarge1
      · rw [hblock1 (i-1) (by omega) (by omega)]
        decide
    · exact hblock1 i hi (by omega)
    · rw [hblock1 (i+1) (by omega) (by omega)]
      decide
  have hblock3 : ∀ i, 17≤i → i≤28 → q3 i=18 := by
    intro i hi hi28
    apply (fortyExitPrior% nongrowing_eighteen_cell) q2 L i ha2 hmode2
      (by omega) (by omega)
    · by_cases hi17 : i=17
      · subst i
        simpa only [Nat.reduceSub] using hlarge2
      · rw [hblock2 (i-1) (by omega) (by omega)]
        decide
    · exact hblock2 i hi (by omega)
    · rw [hblock2 (i+1) (by omega) (by omega)]
      decide
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,q2)=(L,q2)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,q3)=(L,q3)
    rw [hw2]
  rw [hi3]
  exact ⟨rfl,hblock3⟩

private theorem original_thirtyeight_impossible
    (tau W F t V W0 : Nat) (g final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (htime : t+21=tau) (hV : 38<V)
    (h11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j<38 → columnSum c V j=18) : False := by
  obtain ⟨hs,terminal,b,d,r,_hterminal,_hb,_hd,_hr,hrep,frame⟩ := same
  have hterminal11 : columnSum terminal V 11=10 :=
    (hrep 11 (by omega)).trans h11
  have hterminalBlock : ∀ j, 12≤j → j<38 → columnSum terminal V j=18 := by
    intro j hj hj38
    rw [hrep j (by omega)]
    exact hblock j hj hj38
  obtain ⟨hS0,hS13,hSBlock⟩ := same_successor_thirtyeight_seed V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) frame hV hterminal11 hterminalBlock
  obtain ⟨hS1,hS2,hS3⟩ := same_successor_front V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) frame
  let Q := columnSum s W0
  let K := W0+1
  have hK : K=V+2 := by
    have hw := frame.width_RS
    dsimp [K]
    omega
  have hmodeS : carry Q W0=1 :=
    OverflowNormalizationNine.outer_large_overflow Q W0 frame.admissible_S (by change 10≤columnSum s W0 0; omega)
  have hwS : nextWidth Q W0=K := by
    simp only [nextWidth,hmodeS,if_neg (show (1:Nat)≠0 by decide),K]
  have hSfirst : carry Q 1=1 := by
    change (columnSum s W0 0+0)/10=1
    rw [hS0]
    all_goals decide +kernel
  have hQ0 : nextColumns Q W0 0=1 := by
    have he := next_column_overflow_outer Q W0 frame.admissible_S.1 hmodeS
    rw [hSfirst] at he
    change nextColumns Q W0 0+10*1=columnSum s W0 0+1 at he
    rw [hS0] at he
    omega
  have hQ1 : nextColumns Q W0 1=5 := by
    have hq0 : Q 0=10 := hS0
    have hq1 : Q 1=4 := hS1
    have he := ordinary_adjacent_emission Q W0 0 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq0]; decide)
      (by simpa only [Nat.reduceAdd,hq1] using (show (4:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq0,hq1,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ2 : nextColumns Q W0 2=9 := by
    have hq1 : Q 1=4 := hS1
    have hq2 : Q 2=14 := hS2
    have he := ordinary_adjacent_emission Q W0 1 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq1]; decide)
      (by simpa only [Nat.reduceAdd,hq2] using (show (14:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq1,hq2,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ3 : nextColumns Q W0 3=12 := by
    have hq2 : Q 2=14 := hS2
    have hq3 : Q 3=16 := hS3
    have he := ordinary_adjacent_emission Q W0 2 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq2]; decide)
      (by simpa only [Nat.reduceAdd,hq3] using (show (16:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq2,hq3,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ14 : nextColumns Q W0 14=15 := by
    have hq13 : Q 13=15 := hS13
    have hq14 : Q 14=18 := hSBlock 14 (by decide) (by decide)
    have he := ordinary_adjacent_emission Q W0 13 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq13]; decide)
      (by simpa only [Nat.reduceAdd,hq14] using (show (18:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq13,hq14,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQBlock : ∀ j, 15≤j → j≤34 → nextColumns Q W0 j=18 := by
    have hp := (topExitWidthPrior% eighteen_iter_width_interval) Q W0 14 34 1
      frame.admissible_S (by have hw := frame.width_RS; omega) hSBlock
    simp only [iterPairs,hwS] at hp
    intro j hj hj34
    exact hp.2 j (by omega) (by dsimp [K]; omega)
  have hscan : Canonical (value s W0) s W0 :=
    ⟨hs.1,hs.2.1,hs.2.2.1,rfl⟩
  obtain ⟨f,hf,hFrep⟩ := iterPairs_representation (value s W0) s Q W0 1
    hscan (fun _ _ => rfl)
  have hiter1 : iterPairs Q W0 1=(K,nextColumns Q W0) := by
    change (nextWidth Q W0,nextColumns Q W0)=(K,nextColumns Q W0)
    rw [hwS]
  rw [hiter1] at hf hFrep
  have hfActual : Canonical (orbit 196 (t+8)) f K := by
    have h := hf
    rw [hs.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hfa : Admissible K (columnSum f K) := canonical_admissible _ _ _ hfActual
  have hF0 : columnSum f K 0=1 := by
    rw [hFrep 0 (by omega)]
    exact hQ0
  have hF1 : columnSum f K 1=5 := by
    rw [hFrep 1 (by omega)]
    exact hQ1
  have hF2 : columnSum f K 2=9 := by
    rw [hFrep 2 (by omega)]
    exact hQ2
  have hF3 : columnSum f K 3=12 := by
    rw [hFrep 3 (by omega)]
    exact hQ3
  have hF14 : columnSum f K 14=15 := by
    rw [hFrep 14 (by omega)]
    exact hQ14
  have hFBlock : ∀ j, 15≤j → j≤34 → columnSum f K j=18 := by
    intro j hj hj34
    rw [hFrep j (by omega)]
    exact hQBlock j hj hj34
  obtain ⟨hthreeWidth,hthree15,hthreeBlock⟩ := first_boundary_three_nongrowing
    (columnSum f K) K hfa (by omega) hF0 hF14 hFBlock
  have hthreeHead := (three_nongrowing_front
    (columnSum f K) K hfa (by omega) hF0 hF1 hF2 hF3).2
  have hfCan : Canonical (value f K) f K :=
    ⟨hfActual.1,hfActual.2.1,hfActual.2.2.1,rfl⟩
  obtain ⟨z,hz,hZrep⟩ := iterPairs_representation (value f K) f (columnSum f K) K 3
    hfCan (fun _ _ => rfl)
  rw [hthreeWidth] at hz hZrep
  have hzActual : Canonical (orbit 196 (t+11)) z K := by
    have h := hz
    rw [hfActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hza : Admissible K (columnSum z K) := canonical_admissible _ _ _ hzActual
  have hZ0 : columnSum z K 0=10 := by
    rw [hZrep 0 (by omega)]
    exact hthreeHead
  have hZ15 : columnSum z K 15=17 := by
    rw [hZrep 15 (by omega)]
    exact hthree15
  have hZBlock : ∀ j, 16≤j → j≤31 → columnSum z K j=18 := by
    intro j hj hj31
    rw [hZrep j (by omega)]
    exact hthreeBlock j hj hj31
  let J := K+1
  have hJ : J=V+3 := by dsimp [J]; omega
  have hmodeZ : carry (columnSum z K) K=1 :=
    OverflowNormalizationNine.outer_large_overflow (columnSum z K) K hza (by omega)
  have hwZ : nextWidth (columnSum z K) K=J := by
    simp only [nextWidth,hmodeZ,if_neg (show (1:Nat)≠0 by decide),J]
  have hZfirst : carry (columnSum z K) 1=1 := by
    change (columnSum z K 0+0)/10=1
    rw [hZ0]
    all_goals decide +kernel
  have hY0 : nextColumns (columnSum z K) K 0=1 := by
    have he := next_column_overflow_outer (columnSum z K) K hza.1 hmodeZ
    rw [hZfirst,hZ0] at he
    omega
  have hY16 : nextColumns (columnSum z K) K 16=17 := by
    have hZ16 : columnSum z K 16=18 := hZBlock 16 (by decide) (by decide)
    have he := ordinary_adjacent_emission (columnSum z K) K 15 hza hmodeZ
      (by omega) (by rw [hZ15]; decide)
      (by simpa only [Nat.reduceAdd,hZ16] using (show (18:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hZ15,hZ16,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hYBlock : ∀ j, 17≤j → j≤31 → nextColumns (columnSum z K) K j=18 := by
    have hp := (topExitWidthPrior% eighteen_iter_width_interval) (columnSum z K) K 16 31 1
      hza (by omega) hZBlock
    simp only [iterPairs,hwZ] at hp
    intro j hj hj31
    exact hp.2 j (by omega) (by dsimp [J]; omega)
  have hzCan : Canonical (value z K) z K :=
    ⟨hzActual.1,hzActual.2.1,hzActual.2.2.1,rfl⟩
  obtain ⟨y,hy,hYrep⟩ := iterPairs_representation (value z K) z (columnSum z K) K 1
    hzCan (fun _ _ => rfl)
  have hiterZ1 : iterPairs (columnSum z K) K 1=(J,nextColumns (columnSum z K) K) := by
    change (nextWidth (columnSum z K) K,nextColumns (columnSum z K) K)=
      (J,nextColumns (columnSum z K) K)
    rw [hwZ]
  rw [hiterZ1] at hy hYrep
  have hyActual : Canonical (orbit 196 (t+12)) y J := by
    have h := hy
    rw [hzActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hya : Admissible J (columnSum y J) := canonical_admissible _ _ _ hyActual
  have hYactual0 : columnSum y J 0=1 := by
    rw [hYrep 0 (by omega)]
    exact hY0
  have hYactual16 : columnSum y J 16=17 := by
    rw [hYrep 16 (by omega)]
    exact hY16
  have hYactualBlock : ∀ j, 17≤j → j≤31 → columnSum y J j=18 := by
    intro j hj hj31
    rw [hYrep j (by omega)]
    exact hYBlock j hj hj31
  obtain ⟨hnextThreeWidth,hnextThreeBlock⟩ := second_boundary_three_nongrowing
    (columnSum y J) J hya (by omega) hYactual0 hYactual16 hYactualBlock
  have hyCan : Canonical (value y J) y J :=
    ⟨hyActual.1,hyActual.2.1,hyActual.2.2.1,rfl⟩
  obtain ⟨x,hx,hXrep⟩ := iterPairs_representation (value y J) y (columnSum y J) J 3
    hyCan (fun _ _ => rfl)
  rw [hnextThreeWidth] at hx hXrep
  have hxActual : Canonical (orbit 196 (t+15)) x J := by
    have h := hx
    rw [hyActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hXBlock : ∀ j, 17≤j → j≤28 → columnSum x J j=18 := by
    intro j hj hj28
    rw [hXrep j (by omega)]
    exact hnextThreeBlock j hj hj28
  have incoming := segment0.incoming
  have htime' : tau-1=(t+15)+5 := by omega
  rw [htime',LychrelCertificates.orbit_add,← hxActual.2.2.2] at incoming
  have hxCan : Canonical (value x J) x J :=
    ⟨hxActual.1,hxActual.2.1,hxActual.2.2.1,rfl⟩
  obtain ⟨u,hu,hfuture⟩ := iterPairs_representation (value x J) x (columnSum x J) J 5
    hxCan (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ := canonical_unique hu incoming
  have hfutureW := hfuture
  have hdigitsW := hdigits
  rw [hwidth] at hfutureW hdigitsW
  have hcolumns : ∀ j, j<W →
      (iterPairs (columnSum x J) J 5).2 j=columnSum g W j := by
    intro j hj
    rw [← hfutureW j hj]
    simp only [columnSum,reflected]
    rw [hdigitsW j hj,hdigitsW (W-1-j) (by omega)]
  have hprop := (topExitWidthPrior% eighteen_iter_width_interval)
    (columnSum x J) J 17 28 5 (canonical_admissible _ _ _ hxActual)
    (by omega) hXBlock
  rw [hwidth] at hprop
  have hJW : J≤W := hprop.1
  have h22 : columnSum g W 22=18 := by
    rw [← hcolumns 22 (by omega)]
    exact hprop.2 22 (by decide) (by omega)
  have h23 : columnSum g W 23=18 := by
    rw [← hcolumns 23 (by omega)]
    exact hprop.2 23 (by decide) (by omega)
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  have hleft : columnSum g W 22≠9 := by rw [h22]; decide
  have hright : columnSum g W (22+1)≠9 := by
    simpa only [Nat.reduceAdd,h23] using (show (18:Nat)≠9 by decide)
  have hb := growing_low_ordinary_weight_bound (columnSum g W) W 22
    (canonical_admissible _ _ _ segment0.incoming) hlow (by omega) hleft hright
  simp only [Nat.reduceAdd,h22,h23,digitWeight,Nat.reduceMod,Nat.reduceDiv] at hb
  omega

def OriginalNineRunThirtyEightExcludedHistory
    (W t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunFortyExcludedHistory W t tI L N M V K0 W0 v i h g f e a p c s ∧
  ∀ k, 16≤k → k+1<L →
    DecimalDigits.carry (columnSum e L) (L-k)=0 →
    (∀ m, 16≤m → m<k → columnSum e L m=9) →
    k%2=0 → k≤36

theorem original_nine_run_exit_below_thirtyeight
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    OriginalNineRunThirtyEightExcludedHistory W t tI L N M V K0 W0 v i h g f e a p c s := by
  have old := original_nine_run_exit_below_forty tau W F t tI L N M V K0 W0 v
    gFinal final i h g f e a p c s segment0 frame time0 history
    hi7 hi8 hi9 hi12 hi13
  refine ⟨old,?_⟩
  intro k hk16 hkL hEr run heven
  have bound := old.2 k hk16 hkL hEr run heven
  by_cases hk : k≤36
  · exact hk
  have hk38 : k=38 := by omega
  subst k
  have same : SameCOriginalSuccessorFrame t V W0 c s :=
    history.1.1.1.1.1.1.2.2.1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have hC11 : columnSum c V 11=10 :=
    (eleven hi7 hi8 hi9).terminal_eleventh.2.2.1
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have base := twelve.previous.previous.previous.previous.previous_ninth.previous_ports.previous_remaining.previous.previous.1
  have fourteen := refine_fourteen_arm R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12
  obtain ⟨_oldFourteen,_incomingFourteen,_hH12,_hG12,_hF12,hE12,hA12,hP12,hC12,hnext13⟩ := fourteen
  have hE13 : columnSum e L 13=9 := by
    rcases hnext13 with h9 | h10 | h11 | h14
    · have hv := h9.1
      omega
    · exact h10.2.2.2.2
    · have hv := h11.1
      omega
    · have hv := h14.1
      omega
  have parity := refine_fourteen_ten_nine_run_parity R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_kept,_hI14,_hJ14,_hH14,_hG14,_hF14,hE14,_hI15,
    _hH15,_hG15,_hF15,hE15,_hIR16,_hHR16,_hGR16,_hFR16,_hER16,
    _h16L,_hcases,_exit⟩ := parity
  have hErun : ∀ m, 12≤m → m<38 → columnSum e L m=9 := by
    intro m hm hmk
    by_cases h12 : m=12
    · simpa only [h12] using hE12
    by_cases h13 : m=13
    · simpa only [h13] using hE13
    by_cases h14 : m=14
    · simpa only [h14] using hE14
    by_cases h15 : m=15
    · simpa only [h15] using hE15
    exact run m (by omega) hmk
  have hArun := (topExitLengthPrior% nine_interval_to_eighteen) (columnSum e L) (columnSum a N)
    L N 38 base.admissible_E frame.width_EA frame.mode_E frame.map_EA
    hk16 hkL hA12 hEr hErun
  have hPrun := (topExitLengthPrior% growing_eighteen_interval) (columnSum a N) (columnSum p M)
    N M 38 base.admissible_A frame.width_AP frame.mode_A frame.map_AP
    (by have hw := frame.width_EA; omega) hP12 hArun
  have hCrun := (topExitLengthPrior% growing_eighteen_interval) (columnSum p M) (columnSum c V)
    M V 38 base.admissible_P frame.width_PC frame.mode_P frame.map_PC
    (by have hw1 := frame.width_EA; have hw2 := frame.width_AP; omega) hC12 hPrun
  exact False.elim (original_thirtyeight_impossible tau W F t V W0 gFinal final c s
    segment0 same time0
    (by
      have hw1 := frame.width_EA
      have hw2 := frame.width_AP
      have hw3 := frame.width_PC
      omega) hC11 hCrun)

theorem original_firstp_nine_run_below_thirtyeight
    (tau W F P V R S v : Nat) (g final p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v p c s) :
    OriginalFirstHitFirstFamilyLink tau W F P V R S v g final p c s ∧
    ∃ e a U N,
      (2≤tau-19 ∧ (tau-19)-2<tau-19 ∧ ((tau-19)-2)+7=(tau-19)+5 ∧
        FirstGrowingActualFrame ((tau-19)-2) U N P V v e a p c ∧
        FirstGrowingActualEighthHistory ((tau-19)-2) U N P V v e a p c ∧
        OriginalFifthActualSuccessorHistory ((tau-19)-2) R S s) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunThirtyEightExcludedHistory W
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s) := by
  have linked := first_hit_first_family_original_link
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨e,a,U,N,ht,hage,htime,frame,eighth,successor⟩ := old.2
  refine ⟨linked,e,a,U,N,⟨ht,hage,htime,frame,eighth,successor⟩,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_exit_below_thirtyeight tau W F ((tau-19)-2) tI U N P V R S v
    g final i h q f e a p c s segment0 frame (by omega) history
    hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunThirtyEightExitObstruction

#print axioms CapActualFirstHitNineRunThirtyEightExitObstruction.original_nine_run_exit_below_thirtyeight
#print axioms CapActualFirstHitNineRunThirtyEightExitObstruction.original_firstp_nine_run_below_thirtyeight
