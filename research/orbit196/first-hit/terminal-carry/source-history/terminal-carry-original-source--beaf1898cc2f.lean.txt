import Lean
import P196.CapActualFirstHitNineRunTwentySixExitObstruction
import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
import P196.CapActualThreeSevenSixNineSeventeenObstruction

/-! The new contact argument uses a high right neighbor at C25. The previously
reviewed original forward chain after its S seed is retained explicitly; the
three boundary lemmas are reused by their exact private interfaces. This draft
does not replace or re-execute its unchanged predecessor. -/
namespace CapActualFirstHitNineRunTwentyFourContactObstruction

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

macro "twentyFourPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentySixExitObstruction
    (`CapActualFirstHitNineRunTwentySixExitObstruction ++ n.getId)))

macro "twentyFourZero%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualThreeSevenSixNineSeventeenObstruction
    (`CapActualThreeSevenSixNineSeventeenObstruction ++ n.getId)))

/-- Position-specific reuse of the accepted zero-cell identity. -/
private theorem following_contact_positive
    (F E : Nat → Nat) (L k : Nat) (ha : Admissible L F)
    (hmode : carry F L=0)
    (hmap : ∀ j, j<L → nextColumns F L j=E j)
    (hinside : k+1<L) (hF : F k=9) (hforward : carry F k=1)
    (hback : carry F (L-(k+1))=0) :
    1≤E (k+1) := by
  have hnext : carry F (k+1)=1 := by
    change (F k+carry F k)/10=1
    rw [hF,hforward]
    all_goals decide +kernel
  by_cases hezero : E (k+1)=0
  · have hr := (folded_carry_transition F L (k+1) hinside ha.2.2.2.1).2
    rw [hback] at hr
    have hz := carry_bounded F L ha.2.2.1 (L-1-(k+1)) (by omega)
    have he := folded_emission_no_overflow F L (k+1) hinside ha.2.2.2.1 hmode
    rw [hmap (k+1) hinside,hezero] at he
    change 0=(F (k+1)+carry F (k+1))%10+
      (F (k+1)+carry F (L-1-(k+1)))%10 at he
    rw [hnext] at he
    have contradiction := (twentyFourZero% zero_output_cell)
      (F (k+1)) 1 0 (carry F (L-1-(k+1))) (by decide) (by omega)
      (by
        change (F (k+1)+carry F (L-1-(k+1)))/10=0
        exact hr.symm)
      (by
        change 0=(F (k+1)+1)%10+
          (F (k+1)+carry F (L-1-(k+1)))%10
        exact he)
    omega
  · omega


private theorem contact_right_buffer
    (E A P C : Nat → Nat) (L N M V : Nat)
    (haE : Admissible L E) (haA : Admissible N A) (haP : Admissible M P)
    (hEA : L+1=N) (hAP : N+1=M) (hPC : M+1=V)
    (hmE : carry E L=1) (hmA : carry A N=1) (hmP : carry P M=1)
    (mapEA : ∀ j, j<N → nextColumns E L j=A j)
    (mapAP : ∀ j, j<M → nextColumns A N j=P j)
    (mapPC : ∀ j, j<V → nextColumns P M j=C j)
    (hL : 26<L) (hA12 : A 12=18) (hP12 : P 12=18) (hC12 : C 12=18)
    (hback : carry E (L-25)=0)
    (h9 : ∀ j, 12≤j → j<25 → E j=9)
    (hpositive : 1≤E 25) :
    (∀ j, 12≤j → j<25 → C j=18) ∧ 10≤C 25 := by
  have hA := (topExitLengthPrior% nine_interval_to_eighteen) E A L N 25
    haE hEA hmE mapEA (by decide) hL hA12 hback h9
  have hP := (topExitLengthPrior% growing_eighteen_interval) A P N M 25
    haA hAP hmA mapAP (by omega) hP12 hA
  have hC := (topExitLengthPrior% growing_eighteen_interval) P C M V 25
    haP hPC hmP mapPC (by omega) hC12 hP
  have hEr := (folded_carry_transition E L 25 (by omega) haE.2.2.2.1).2
  rw [hback] at hEr
  have hsmall : E 25≤9 := by omega
  have hforward24 : carry E 24=0 := by
    have hb := carry_bounded E L haE.2.2.1 24 (by omega)
    have he := folded_emission_overflow E L 24 (by omega) hmE
    rw [mapEA 24 (by omega),hA 24 (by decide) (by decide),
      h9 24 (by decide) (by decide)] at he
    have hdigit : extended E L (L-24)≤9 := by
      rw [extended,if_pos (by omega),output]
      have hm := Nat.mod_lt (E (L-24)+carry E (L-24)) (by decide : 0<10)
      omega
    by_cases hz : carry E 24=0
    · exact hz
    · have hone : carry E 24=1 := by omega
      rw [hone] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
  have hforward25 : carry E 25=0 := by
    change (E 24+carry E 24)/10=0
    rw [h9 24 (by decide) (by decide),hforward24]
    all_goals decide +kernel
  have hmirror := haE.2.2.2.1 24 (by omega)
  have hmirrorIndex : L-1-24=L-25 := by omega
  rw [hmirrorIndex] at hmirror
  have heA := folded_emission_overflow E L 25 (by omega) hmE
  rw [mapEA 25 (by omega),hforward25,extended,if_pos (by omega),output,
    hback,← hmirror,h9 24 (by decide) (by decide)] at heA
  simp only [Nat.add_zero,Nat.reduceMod] at heA
  rw [Nat.mod_eq_of_lt (by omega)] at heA
  have hA25 : 10≤A 25 := by omega
  have hbA := haA.2.2.1 25 (by omega)
  have heP := ordinary_adjacent_emission A N 24 haA hmA
    (by omega) (by rw [hA 24 (by decide) (by decide)]; decide)
    (by change A 25≠9; omega)
  rw [mapAP (24+1) (by omega)] at heP
  simp only [Nat.reduceAdd,hA 24 (by decide) (by decide),
    digitWeight,Nat.reduceMod,Nat.reduceDiv] at heP
  have hP25 : 10≤P 25 := by omega
  have hbP := haP.2.2.1 25 (by omega)
  have heC := ordinary_adjacent_emission P M 24 haP hmP
    (by omega) (by rw [hP 24 (by decide) (by decide)]; decide)
    (by change P 25≠9; omega)
  rw [mapPC (24+1) (by omega)] at heC
  simp only [Nat.reduceAdd,hP 24 (by decide) (by decide),
    digitWeight,Nat.reduceMod,Nat.reduceDiv] at heC
  exact ⟨hC,by omega⟩

private theorem same_successor_twenty_four_contact_seed
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 26<V) (h10 : C 10=0) (h11 : C 11=10)
    (hblock : ∀ i, 12≤i → i<25 → C i=18)
    (hright : 10≤C 25) :
    S 0=10 ∧ S 4=11 ∧ S 12=13 ∧ S 13=15 ∧
    (∀ i, 14≤i → i≤22 → S i=18) := by
  have hB : ∀ i, 12≤i → i≤24 → B i=18 := by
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
    · by_cases hi24 : i=24
      · subst i
        exact hright
      · rw [hblock (i+1) (by omega) (by omega)]
        decide
  have hB10 : B 10≤2 := by
    have hl := carry_bounded C V frame.admissible_C.2.2.1 10 (by omega)
    have hr := carry_bounded C V frame.admissible_C.2.2.1 (V-1-10) (by omega)
    have he := folded_emission_no_overflow C V 10 (by omega)
      frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 10 (by omega),h10] at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hB11 : B 11=1 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) C V 11 frame.admissible_C
      frame.mode_C (by decide) (by omega)
      (by simpa only [Nat.reduceSub,h10] using (show (0:Nat)≤8 by decide))
      (by rw [hblock 12 (by decide) (by decide)]; decide)
    rw [frame.map_CB 11 (by omega),h11] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hD : ∀ i, 13≤i → i≤23 → D i=18 := by
    intro i hi hi37
    rw [← frame.map_BD i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) B V i frame.admissible_B
      frame.mode_B (by omega) (by omega)
    · rw [hB (i-1) (by omega) (by omega)]
      decide
    · exact hB i (by omega) (by omega)
    · rw [hB (i+1) (by omega) (by omega)]
      decide
  have hD10 : D 10≤6 := by
    have hl := carry_bounded B V frame.admissible_B.2.2.1 10 (by omega)
    have hr := carry_bounded B V frame.admissible_B.2.2.1 (V-1-10) (by omega)
    have he := folded_emission_no_overflow B V 10 (by omega)
      frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 10 (by omega)] at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hD11 : D 11=3 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) B V 11 frame.admissible_B
      frame.mode_B (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show B 10≤8 by omega))
      (by rw [hB 12 (by decide) (by decide)]; decide)
    rw [frame.map_BD 11 (by omega),hB11] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hD12 : D 12=17 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) B V 12 frame.admissible_B
      frame.mode_B (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show B 11≤8 by omega))
      (by rw [hB 13 (by decide) (by decide)]; decide)
    rw [frame.map_BD 12 (by omega),hB 12 (by decide) (by decide)] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR11 : R 11=7 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) D V 11 frame.admissible_D
      frame.mode_D (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show D 10≤8 by omega))
      (by simpa only [Nat.reduceAdd,hD12] using (show (10:Nat)≤17 by decide))
    rw [frame.map_DR 11 (by omega),hD11] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR12 : R 12=15 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) D V 12 frame.admissible_D
      frame.mode_D (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show D 11≤8 by omega))
      (by rw [hD 13 (by decide) (by decide)]; decide)
    rw [frame.map_DR 12 (by omega),hD12] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR : ∀ i, 13≤i → i≤22 → R i=18 := by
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
  refine ⟨hS0,?_,?_,?_,?_⟩
  · have hR3 : R 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) frame.prefix_R
    have hR4 : R 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) frame.prefix_R
    have he := ordinary_adjacent_emission R V 3 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR3]; decide)
      (by simpa only [Nat.reduceAdd,hR4] using (show (4:Nat)≠9 by decide))
    rw [frame.map_RS (3+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR3,hR4,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  · have he := ordinary_adjacent_emission R V 11 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR11]; decide)
      (by simpa only [Nat.reduceAdd,hR12] using (show (15:Nat)≠9 by decide))
    rw [frame.map_RS (11+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR11,hR12,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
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

private theorem original_twenty_four_right_buffer_impossible
    (tau W F t V W0 : Nat) (g final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (htime : t+21=tau) (hV : 26<V)
    (h10 : columnSum c V 10=0)
    (h11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j<25 → columnSum c V j=18)
    (hright : 10≤columnSum c V 25) : False := by
  obtain ⟨hs,terminal,b,d,r,_hterminal,_hb,_hd,_hr,hrep,frame⟩ := same
  have hterminal10 : columnSum terminal V 10=0 :=
    (hrep 10 (by omega)).trans h10
  have hterminal11 : columnSum terminal V 11=10 :=
    (hrep 11 (by omega)).trans h11
  have hterminalBlock : ∀ j, 12≤j → j<25 → columnSum terminal V j=18 := by
    intro j hj hj38
    rw [hrep j (by omega)]
    exact hblock j hj hj38
  have hterminalRight : 10≤columnSum terminal V 25 := by
    rw [hrep 25 (by omega)]
    exact hright
  obtain ⟨hS0,hS4,hS12,hS13,hSBlock⟩ := same_successor_twenty_four_contact_seed V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) frame hV hterminal10 hterminal11 hterminalBlock hterminalRight
  obtain ⟨hS1,hS2,hS3⟩ := (thirtyFourPrior% same_successor_front) V W0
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
  have hQ4 : nextColumns Q W0 4=9 := by
    have hq3 : Q 3=16 := hS3
    have hq4 : Q 4=11 := hS4
    have he := ordinary_adjacent_emission Q W0 3 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq3]; decide)
      (by simpa only [Nat.reduceAdd,hq4] using (show (11:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq3,hq4,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ13 : nextColumns Q W0 13=10 := by
    have hq12 : Q 12=13 := hS12
    have hq13 : Q 13=15 := hS13
    have he := ordinary_adjacent_emission Q W0 12 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq12]; decide)
      (by simpa only [Nat.reduceAdd,hq13] using (show (15:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq12,hq13,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQ14 : nextColumns Q W0 14=15 := by
    have hq13 : Q 13=15 := hS13
    have hq14 : Q 14=18 := hSBlock 14 (by decide) (by decide)
    have he := ordinary_adjacent_emission Q W0 13 frame.admissible_S hmodeS
      (by have hw := frame.width_RS; omega)
      (by rw [hq13]; decide)
      (by simpa only [Nat.reduceAdd,hq14] using (show (18:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hq13,hq14,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hQBlock : ∀ j, 15≤j → j≤22 → nextColumns Q W0 j=18 := by
    have hp := (topExitWidthPrior% eighteen_iter_width_interval) Q W0 14 22 1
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
  have hF4 : columnSum f K 4=9 := by
    rw [hFrep 4 (by omega)]
    exact hQ4
  have hF13 : columnSum f K 13=10 := by
    rw [hFrep 13 (by omega)]
    exact hQ13
  have hF14 : columnSum f K 14=15 := by
    rw [hFrep 14 (by omega)]
    exact hQ14
  have hFBlock : ∀ j, 15≤j → j≤22 → columnSum f K j=18 := by
    intro j hj hj34
    rw [hFrep j (by omega)]
    exact hQBlock j hj hj34
  obtain ⟨hthreeWidth,hthree14,hthree15,hthreeBlock,hthreeRight⟩ := (twentyFourPrior% first_boundary_with_right_buffer)
    (columnSum f K) K hfa (by omega) hF0 hF13 hF14 hFBlock
  have hthreeHead := ((thirtyFourPrior% three_nongrowing_front)
    (columnSum f K) K hfa (by omega) hF0 hF1 hF2 hF3).2
  have hthreeSecond := ((twentySixPrior% three_nongrowing_second)
    (columnSum f K) K hfa (by omega) hF0 hF1 hF2 hF3 hF4).2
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
  have hZ1 : columnSum z K 1=5 := by
    rw [hZrep 1 (by omega)]
    exact hthreeSecond
  have hZ14 : columnSum z K 14=11 := by
    rw [hZrep 14 (by omega)]
    exact hthree14
  have hZ15 : columnSum z K 15=17 := by
    rw [hZrep 15 (by omega)]
    exact hthree15
  have hZBlock : ∀ j, 16≤j → j≤21 → columnSum z K j=18 := by
    intro j hj hj31
    rw [hZrep j (by omega)]
    exact hthreeBlock j hj hj31
  have hZ22 : 11≤columnSum z K 22 := by
    rw [hZrep 22 (by omega)]
    exact hthreeRight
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
  have hY1 : nextColumns (columnSum z K) K 1=6 := by
    have he := ordinary_adjacent_emission (columnSum z K) K 0 hza hmodeZ
      (by omega) (by rw [hZ0]; decide)
      (by simpa only [Nat.reduceAdd,hZ1] using (show (5:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hZ0,hZ1,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hY15 : nextColumns (columnSum z K) K 15=10 := by
    have he := ordinary_adjacent_emission (columnSum z K) K 14 hza hmodeZ
      (by omega) (by rw [hZ14]; decide)
      (by simpa only [Nat.reduceAdd,hZ15] using (show (17:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hZ14,hZ15,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hY16 : nextColumns (columnSum z K) K 16=17 := by
    have hZ16 : columnSum z K 16=18 := hZBlock 16 (by decide) (by decide)
    have he := ordinary_adjacent_emission (columnSum z K) K 15 hza hmodeZ
      (by omega) (by rw [hZ15]; decide)
      (by simpa only [Nat.reduceAdd,hZ16] using (show (18:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hZ15,hZ16,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hYBlock : ∀ j, 17≤j → j≤21 → nextColumns (columnSum z K) K j=18 := by
    have hp := (topExitWidthPrior% eighteen_iter_width_interval) (columnSum z K) K 16 21 1
      hza (by omega) hZBlock
    simp only [iterPairs,hwZ] at hp
    intro j hj hj31
    exact hp.2 j (by omega) (by dsimp [J]; omega)
  have hY22 : 11≤nextColumns (columnSum z K) K 22 := by
    have hZ21 : columnSum z K 21=18 := hZBlock 21 (by decide) (by decide)
    have hb := hza.2.2.1 22 (by omega)
    have he := ordinary_adjacent_emission (columnSum z K) K 21 hza hmodeZ
      (by omega) (by rw [hZ21]; decide)
      (by simpa only [Nat.reduceAdd] using (show columnSum z K 22≠9 by omega))
    simp only [Nat.reduceAdd,hZ21,digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
    omega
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
  have hYactual1 : columnSum y J 1=6 := by
    rw [hYrep 1 (by omega)]
    exact hY1
  have hYactual15 : columnSum y J 15=10 := by
    rw [hYrep 15 (by omega)]
    exact hY15
  have hYactual16 : columnSum y J 16=17 := by
    rw [hYrep 16 (by omega)]
    exact hY16
  have hYactualBlock : ∀ j, 17≤j → j≤21 → columnSum y J j=18 := by
    intro j hj hj31
    rw [hYrep j (by omega)]
    exact hYBlock j hj hj31
  have hYactual22 : 11≤columnSum y J 22 := by
    rw [hYrep 22 (by omega)]
    exact hY22
  obtain ⟨hnextThreeWidth,hnextThree16,hnextThreeBlock,hnextThreeRight⟩ :=
    (twentyFourPrior% second_boundary_with_right_buffer)
      (columnSum y J) J hya (by omega) hYactual0 hYactual15 hYactual16
      hYactualBlock hYactual22
  have hnextThreeHead := ((twentySixPrior% one_six_three_head)
    (columnSum y J) J hya (by omega) hYactual0 hYactual1).2
  have hyCan : Canonical (value y J) y J :=
    ⟨hyActual.1,hyActual.2.1,hyActual.2.2.1,rfl⟩
  obtain ⟨x,hx,hXrep⟩ := iterPairs_representation (value y J) y (columnSum y J) J 3
    hyCan (fun _ _ => rfl)
  rw [hnextThreeWidth] at hx hXrep
  have hxActual : Canonical (orbit 196 (t+15)) x J := by
    have h := hx
    rw [hyActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hxa : Admissible J (columnSum x J) := canonical_admissible _ _ _ hxActual
  have hX0 : columnSum x J 0=10 := by
    rw [hXrep 0 (by omega)]
    exact hnextThreeHead
  have hX16 : columnSum x J 16=7 := by
    rw [hXrep 16 (by omega)]
    exact hnextThree16
  have hXBlock : ∀ j, 17≤j → j≤20 → columnSum x J j=18 := by
    intro j hj hj28
    rw [hXrep j (by omega)]
    exact hnextThreeBlock j hj hj28
  have hX21 : 15≤columnSum x J 21 := by
    rw [hXrep 21 (by omega)]
    exact hnextThreeRight
  let O := J+1
  have hO : O=V+4 := by dsimp [O]; omega
  have hmodeX : carry (columnSum x J) J=1 :=
    OverflowNormalizationNine.outer_large_overflow (columnSum x J) J hxa (by omega)
  have hwX : nextWidth (columnSum x J) J=O := by
    simp only [nextWidth,hmodeX,if_neg (show (1:Nat)≠0 by decide),O]
  have hXfirst : carry (columnSum x J) 1=1 := by
    change (columnSum x J 0+0)/10=1
    rw [hX0]
    all_goals decide +kernel
  have hW0 : nextColumns (columnSum x J) J 0=1 := by
    have he := next_column_overflow_outer (columnSum x J) J hxa.1 hmodeX
    rw [hXfirst,hX0] at he
    omega
  have hW17 : nextColumns (columnSum x J) J 17=16 := by
    have hX17 : columnSum x J 17=18 := hXBlock 17 (by decide) (by decide)
    have he := ordinary_adjacent_emission (columnSum x J) J 16 hxa hmodeX
      (by omega) (by rw [hX16]; decide)
      (by simpa only [Nat.reduceAdd,hX17] using (show (18:Nat)≠9 by decide))
    simpa only [Nat.reduceAdd,hX16,hX17,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  have hWBlock : ∀ j, 18≤j → j≤20 → nextColumns (columnSum x J) J j=18 := by
    have hp := (topExitWidthPrior% eighteen_iter_width_interval) (columnSum x J) J 17 20 1
      hxa (by omega) hXBlock
    simp only [iterPairs,hwX] at hp
    intro j hj hj24
    exact hp.2 j (by omega) (by dsimp [O]; omega)
  have hW21 : 15≤nextColumns (columnSum x J) J 21 := by
    have hX20 : columnSum x J 20=18 := hXBlock 20 (by decide) (by decide)
    have hb := hxa.2.2.1 21 (by omega)
    have he := ordinary_adjacent_emission (columnSum x J) J 20 hxa hmodeX
      (by omega) (by rw [hX20]; decide)
      (by simpa only [Nat.reduceAdd] using (show columnSum x J 21≠9 by omega))
    simp only [Nat.reduceAdd,hX20,digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
    omega
  have hxCan : Canonical (value x J) x J :=
    ⟨hxActual.1,hxActual.2.1,hxActual.2.2.1,rfl⟩
  obtain ⟨w,hw,hWrep⟩ := iterPairs_representation (value x J) x (columnSum x J) J 1
    hxCan (fun _ _ => rfl)
  have hiterX1 : iterPairs (columnSum x J) J 1=(O,nextColumns (columnSum x J) J) := by
    change (nextWidth (columnSum x J) J,nextColumns (columnSum x J) J)=
      (O,nextColumns (columnSum x J) J)
    rw [hwX]
  rw [hiterX1] at hw hWrep
  have hwActual : Canonical (orbit 196 (t+16)) w O := by
    have h := hw
    rw [hxActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hwa : Admissible O (columnSum w O) := canonical_admissible _ _ _ hwActual
  have hWactual0 : columnSum w O 0=1 := by
    rw [hWrep 0 (by omega)]
    exact hW0
  have hWactual17 : columnSum w O 17=16 := by
    rw [hWrep 17 (by omega)]
    exact hW17
  have hWactualBlock : ∀ j, 18≤j → j≤20 → columnSum w O j=18 := by
    intro j hj hj24
    rw [hWrep j (by omega)]
    exact hWBlock j hj hj24
  have hWactual21 : 15≤columnSum w O 21 := by
    rw [hWrep 21 (by omega)]
    exact hW21
  obtain ⟨hlastWidth,hlastLeft,hlastMiddle,hlastRight⟩ := (twentyFourPrior% last_boundary_with_right_buffer)
    (columnSum w O) O hwa (by omega) hWactual0 hWactual17 hWactualBlock hWactual21
  have hwCan : Canonical (value w O) w O :=
    ⟨hwActual.1,hwActual.2.1,hwActual.2.2.1,rfl⟩
  obtain ⟨v,hv,hVrep⟩ := iterPairs_representation (value w O) w (columnSum w O) O 3
    hwCan (fun _ _ => rfl)
  rw [hlastWidth] at hv hVrep
  have hvActual : Canonical (orbit 196 (t+19)) v O := by
    have h := hv
    rw [hwActual.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hva : Admissible O (columnSum v O) := canonical_admissible _ _ _ hvActual
  have hVleft : 17≤columnSum v O 18 := by
    rw [hVrep 18 (by omega)]
    exact hlastLeft
  have hVmiddle : columnSum v O 19=18 := by
    rw [hVrep 19 (by omega)]
    exact hlastMiddle
  have hVright : 17≤columnSum v O 20 := by
    rw [hVrep 20 (by omega)]
    exact hlastRight
  have incoming := segment0.incoming
  have htime' : tau-1=(t+19)+1 := by omega
  rw [htime',LychrelCertificates.orbit_add,← hvActual.2.2.2] at incoming
  have hvCan : Canonical (value v O) v O :=
    ⟨hvActual.1,hvActual.2.1,hvActual.2.2.1,rfl⟩
  obtain ⟨u,hu,hfuture⟩ := iterPairs_representation (value v O) v (columnSum v O) O 1
    hvCan (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ := canonical_unique hu incoming
  have hfutureW := hfuture
  have hdigitsW := hdigits
  rw [hwidth] at hfutureW hdigitsW
  have hwV : nextWidth (columnSum v O) O=W := by
    simpa only [iterPairs] using hwidth
  have hOW : O≤W := by
    rw [← hwV]
    unfold nextWidth
    split <;> omega
  have hcolumns : ∀ j, j<W →
      nextColumns (columnSum v O) O j=columnSum g W j := by
    intro j hj
    change (iterPairs (columnSum v O) O 1).2 j=columnSum g W j
    rw [← hfutureW j hj]
    simp only [columnSum,reflected]
    rw [hdigitsW j hj,hdigitsW (W-1-j) (by omega)]
  have pair : ∃ j, j+1<W ∧ 14≤columnSum g W j ∧ 14≤columnSum g W (j+1) := by
    by_cases hmodeV : carry (columnSum v O) O=0
    · have hl := carry_bounded (columnSum v O) O hva.2.2.1 18 (by omega)
      have hr := carry_bounded (columnSum v O) O hva.2.2.1 (O-1-18) (by omega)
      have hbound := hva.2.2.1 18 (by omega)
      have h18 := folded_emission_no_overflow (columnSum v O) O 18 (by omega)
        hva.2.2.2.1 hmodeV
      change nextColumns (columnSum v O) O 18=
        (columnSum v O 18+carry (columnSum v O) 18)%10+
        (columnSum v O 18+carry (columnSum v O) (O-1-18))%10 at h18
      have hleft : 14≤nextColumns (columnSum v O) O 18 := by omega
      have h19 := (fortyExitPrior% nongrowing_eighteen_cell) (columnSum v O) O 19
        hva hmodeV (by decide) (by omega)
        (by simpa only [Nat.reduceSub] using (show 10≤columnSum v O 18 by omega))
        hVmiddle
        (by simpa only [Nat.reduceAdd] using (show 10≤columnSum v O 20 by omega))
      refine ⟨18,by omega,?_,?_⟩
      · rw [← hcolumns 18 (by omega)]
        exact hleft
      · change 14≤columnSum g W 19
        rw [← hcolumns 19 (by omega),h19]
        decide
    · have hmodeV1 : carry (columnSum v O) O=1 := by
        have hb := carry_bounded (columnSum v O) O hva.2.2.1 O (by omega)
        omega
      have hbound18 := hva.2.2.1 18 (by omega)
      have hbound20 := hva.2.2.1 20 (by omega)
      have h19 := ordinary_adjacent_emission (columnSum v O) O 18 hva hmodeV1
        (by omega) (by omega)
        (by simpa only [Nat.reduceAdd,hVmiddle] using (show (18:Nat)≠9 by decide))
      have h20 := ordinary_adjacent_emission (columnSum v O) O 19 hva hmodeV1
        (by omega) (by rw [hVmiddle]; decide)
        (by simpa only [Nat.reduceAdd] using (show columnSum v O 20≠9 by omega))
      simp only [Nat.reduceAdd,hVmiddle,digitWeight,Nat.reduceMod,Nat.reduceDiv] at h19 h20
      have hleft : 17≤nextColumns (columnSum v O) O 19 := by omega
      have hright : 17≤nextColumns (columnSum v O) O 20 := by omega
      refine ⟨19,by omega,?_,?_⟩
      · rw [← hcolumns 19 (by omega)]
        omega
      · change 14≤columnSum g W 20
        rw [← hcolumns 20 (by omega)]
        omega
  obtain ⟨j,hj,hleft14,hright14⟩ := pair
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  have hga := canonical_admissible _ _ _ segment0.incoming
  have hleftBound := hga.2.2.1 j (by omega)
  have hrightBound := hga.2.2.1 (j+1) hj
  have hleft : columnSum g W j≠9 := by omega
  have hright : columnSum g W (j+1)≠9 := by omega
  have hb := growing_low_ordinary_weight_bound (columnSum g W) W j
    hga hlow hj hleft hright
  have hleftWeight : 5≤digitWeight (columnSum g W j) := by
    unfold digitWeight
    omega
  have hrightWeight : 5≤digitWeight (columnSum g W (j+1)) := by
    unfold digitWeight
    omega
  omega

private theorem original_twenty_four_contact_impossible
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hinside : 25<L)
    (run : ∀ m, 16≤m → m<24 → columnSum e L m=9)
    (hF24 : columnSum f L 24=9) (hE24 : columnSum e L 24=9)
    (hFcarry : carry (columnSum f L) 24=1)
    (hFback : carry (columnSum f L) (L-25)=0)
    (hEback : carry (columnSum e L) (L-25)=0) : False := by
  have same : SameCOriginalSuccessorFrame t V W0 c s :=
    history.1.1.1.1.1.1.2.2.1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have hC10 : columnSum c V 10=0 :=
    (eleven hi7 hi8 hi9).previous.terminal_tenth.2.2.1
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
  have hErun : ∀ m, 12≤m → m<25 → columnSum e L m=9 := by
    intro m hm hmk
    by_cases h12 : m=12
    · simpa only [h12] using hE12
    by_cases h13 : m=13
    · simpa only [h13] using hE13
    by_cases h14 : m=14
    · simpa only [h14] using hE14
    by_cases h15 : m=15
    · simpa only [h15] using hE15
    by_cases h24 : m=24
    · simpa only [h24] using hE24
    exact run m (by omega) (by omega)
  have hL : 26<L := by
    by_cases heq : L=26
    · have hreflect := base.admissible_I.2.2.2.1 12 (by omega)
      have hindex : L-1-12=13 := by omega
      rw [hindex,hi12,hi13] at hreflect
      omega
    · omega
  have hpositive : 1≤columnSum e L 25 :=
    following_contact_positive (columnSum f L) (columnSum e L) L 24
      base.admissible_F base.mode_F base.map_FE hinside hF24 hFcarry hFback
  obtain ⟨hCblock,hCright⟩ := contact_right_buffer
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    hL hA12 hP12 hC12 hEback hErun hpositive
  exact original_twenty_four_right_buffer_impossible tau W F t V W0
    gFinal final c s segment0 same time0
    (by
      have hw1 := frame.width_EA
      have hw2 := frame.width_AP
      have hw3 := frame.width_PC
      omega) hC10 hC11 hCblock hCright

def OriginalNineRunTwentyFourContactHistory
    (W t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunTwentySixExcludedHistory W t tI L N M V K0 W0 v i h g f e a p c s ∧
  ∃ k, (16≤k ∧ k+1<L ∧ ((columnSum i L) k=12 ∨ (columnSum i L) k=13 ∨ (columnSum i L) k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧ DecimalDigits.carry (columnSum h L) k=1 ∧ DecimalDigits.carry (columnSum g L) k=0 ∧ DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧ DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=1 ∧ DecimalDigits.carry (columnSum f L) (L-k)=0 ∧ DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 16≤m → m<k → (columnSum i L) m=9 ∧ (columnSum h L) m=9 ∧ (columnSum g L) m=9 ∧ (columnSum f L) m=9 ∧ (columnSum e L) m=9) ∧ k%2=0 ∧
    ((columnSum i L) k=13 → (columnSum h L) k=6 ∧ (columnSum g L) k=14 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=14 → (columnSum h L) k=9 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧
      DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∧
    ((columnSum i L) k=12 →
    ((columnSum h L) k=4 ∧ (columnSum g L) k=9 ∧ (columnSum f L) k=9 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0) ∨
    ((columnSum h L) k=4 ∧ (columnSum g L) k=10 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧
      (columnSum f L) k=DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=11 ∧ DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=0 ∧
      (columnSum f L) k=2+DecimalDigits.carry (columnSum g L) (L-(k+1)) ∧ (columnSum e L) k=2*(columnSum f L) k+1+DecimalDigits.carry (columnSum f L) (L-(k+1))) ∨
    ((columnSum h L) k=5 ∧ (columnSum g L) k=12 ∧ (columnSum f L) k=4 ∧ (columnSum e L) k=9 ∧
      DecimalDigits.carry (columnSum i L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum h L) (L-(k+1))=1 ∧ DecimalDigits.carry (columnSum g L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum f L) (L-(k+1))=0 ∧ DecimalDigits.carry (columnSum e L) (L-(k+1))=0))) ∧ k≤24 ∧
    (k=24 → columnSum i L k=12 ∧
      (columnSum g L k=10 ∨ columnSum g L k=11 ∨ columnSum g L k=12))

theorem original_nine_run_twenty_four_contact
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
    OriginalNineRunTwentyFourContactHistory W t tI L N M V K0 W0 v i h g f e a p c s := by
  have old := original_nine_run_exit_below_twenty_six tau W F t tI L N M V K0 W0 v
    gFinal final i h g f e a p c s segment0 frame time0 history
    hi7 hi8 hi9 hi12 hi13
  have contact := actual_fourteen_ten_nine_run_twelve_contact
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hi9 hi12 hi13
  obtain ⟨_kept,_hi14,_hi15,_h16,_hcases,k,selected⟩ := contact
  have saved := selected
  rcases selected with ⟨hk16,hkL,hexit,_hIL,_hHL,_hGL,hFL,
    _hIR,_hHR,_hGR,_hFR,hER,run,even,contact13,contact14,contact12⟩
  have hbound := old.2 k hk16 hkL hER
    (fun m hm hmk => (run m hm hmk).2.2.2.2) even
  refine ⟨old,k,saved,hbound,?_⟩
  intro hk
  rcases hk with rfl
  have hbad :
      columnSum f L 24=9 → columnSum e L 24=9 →
      carry (columnSum f L) (L-25)=0 →
      carry (columnSum e L) (L-25)=0 → False := by
    intro hF24 hE24 hFback hEback
    exact original_twenty_four_contact_impossible
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hkL
      (fun m hm hmk => (run m hm hmk).2.2.2.2) hF24 hE24 hFL hFback hEback
  rcases hexit with h12 | h13 | h14
  · refine ⟨h12,?_⟩
    rcases contact12 h12 with h9 | h10 | h11 | h12G
    · obtain ⟨_hh,_hg,hf,he,_hir,_hhr,_hgr,hfr,her⟩ := h9
      exact False.elim (hbad hf he hfr her)
    · exact Or.inl h10.2.1
    · exact Or.inr (Or.inl h11.2.1)
    · exact Or.inr (Or.inr h12G.2.1)
  · obtain ⟨_hh,_hg,hf,he,_hir,_hhr,_hgr,hfr,her⟩ := contact13 h13
    exact False.elim (hbad hf he hfr her)
  · obtain ⟨_hh,_hg,hf,he,_hir,_hhr,_hgr,hfr,her⟩ := contact14 h14
    exact False.elim (hbad hf he hfr her)

theorem original_firstp_nine_run_twenty_four_contact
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
        OriginalNineRunTwentyFourContactHistory W
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s) := by
  have linked := first_hit_first_family_original_link
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨e,a,U,N,ht,hage,htime,frame,eighth,successor⟩ := old.2
  refine ⟨linked,e,a,U,N,⟨ht,hage,htime,frame,eighth,successor⟩,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_twenty_four_contact tau W F ((tau-19)-2) tI U N P V R S v
    g final i h q f e a p c s segment0 frame (by omega) history
    hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunTwentyFourContactObstruction

#print axioms CapActualFirstHitNineRunTwentyFourContactObstruction.original_nine_run_twenty_four_contact
#print axioms CapActualFirstHitNineRunTwentyFourContactObstruction.original_firstp_nine_run_twenty_four_contact
