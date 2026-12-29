import OneEightLow111OneFourReturnReduction

namespace P196.Research.OneEightLow111OneFourFiveSuccessorFilter
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111OneUpperEntry
open P196.Research.OneEightLow111OneFourOddReturn
open P196.Research.OneEightLow111OneFourReturnReduction
open P196.Research.OneEightLow111UpperFourCanonicalReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem nine_nine_or_fourteen_future_bridge
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (qi : q i=9) (qli : carry q i=0) (qhi : carry q (L-i)=1)
    (bli : carry (nextColumns q L) i=1)
    (cli : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (branch :
      (nextColumns q L i=9 ∧ nextColumns (nextColumns q L) (L+1) i=9) ∨
      (nextColumns q L i=14 ∧ nextColumns (nextColumns q L) (L+1) i=
        9+carry (nextColumns q L) ((L+1)-(i+1)))) :
    nextColumns (nextColumns q L) (L+1) i=9 ∧
    carry (nextColumns q L) ((L+1)-(i+1))=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1 ∧
    carry q (i+1)=0 ∧ carry q (L-(i+1))=1 ∧
    carry (nextColumns q L) (i+1)=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0 ∧
    nextColumns q L (i+1)=q (i+1)%10 ∧
    (q (i+1)=9 ∨ q (i+1)=14 ∨ q (i+1)=15 ∨ q (i+1)=16) := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change carry B i=1 at bli
  change carry C i=0 at cli
  change (B i=9 ∧ C i=9) ∨
    (B i=14 ∧ C i=9+carry B ((L+1)-(i+1))) at branch
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  have qhNext : carry q (L-(i+1))=1 := by
    have bit := row_bit q L (L-(i+1)) hq (Nat.sub_le _ _)
    have step := row_high q L i hq (by omega)
    rw [qi,qhi] at step
    omega
  have qlNext : carry q (i+1)=0 := by rw [row_low q i,qi,qli]
  have bNext : B (i+1)=q (i+1)%10 := by
    have step := row_grow q L i hq hi hg
    simpa only [qi,qlNext,qhNext,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using step
  have blNext : carry B (i+1)=1 := by
    have step := row_low B i
    rcases branch with ⟨bi,_ci⟩ | ⟨bi,_ci⟩
    · simpa only [bi,bli,Nat.reduceAdd,Nat.reduceDiv] using step
    · simpa only [bi,bli,Nat.reduceAdd,Nat.reduceDiv] using step
  have qNextLower : 9≤q (i+1) := by
    have bit := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
    have step := row_high q L (i+1) hq hi
    simp only [Nat.add_assoc,Nat.reduceAdd,qhNext] at step
    omega
  have qNextUpper := hq.2.2.1 (i+1) hi
  have bBackBit := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have bBackStep : carry B ((L+1)-(i+1))=
      (B (i+1)+carry B ((L+1)-(i+2)))/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      row_high B (L+1) (i+1) hB (by omega)
  have bBackZero : carry B ((L+1)-(i+1))=0 := by
    by_cases nextNine : q (i+1)=9
    · have bNine : B (i+1)=9 := by simpa only [nextNine,Nat.reduceMod] using bNext
      have nextFrame : P196.Research.NormalSixteenSixRowsFutureCut.Frame q L (i+1) :=
        ⟨nextNine,qlNext,qhNext,bNine,blNext⟩
      have cuts := P196.Research.NormalSixteenSixRowsFutureCut.frame_future_cuts
        q L (i+1) hq hB hi hg hB0 hC0 hsmall nextFrame
      have nextBackZero : carry B ((L+1)-(i+2))=0 := by
        simpa only [B,Nat.add_assoc,Nat.reduceAdd] using cuts.1
      simpa only [bNine,nextBackZero,Nat.add_zero,Nat.reduceDiv] using bBackStep
    · have qDiv : q (i+1)/10=1 := by omega
      have balance := Nat.mod_add_div (q (i+1)) 10
      rw [qDiv] at balance
      have bUpper : B (i+1)≤8 := by omega
      omega
  have cNine : C i=9 := by
    rcases branch with ⟨_bi,ci⟩ | ⟨_bi,ci⟩
    · exact ci
    · simpa only [bBackZero,Nat.add_zero] using ci
  have clNext : carry C (i+1)=0 := by
    simpa only [cNine,cli,Nat.add_zero,Nat.reduceDiv] using row_low C i
  have cBackBit := row_bit C (L+1) ((L+1)-(i+1)) hC (Nat.sub_le _ _)
  have cBackOne : carry C ((L+1)-(i+1))=1 := by
    have emitted := row_ng C (L+1) i hC (by omega) hC0
    have small := hsmall i (by omega)
    simp only [cNine,cli,Nat.add_zero,Nat.reduceMod] at emitted
    omega
  have cNext : C (i+1)=(B (i+1)+1)%10+
      (B (i+1)+carry B ((L+1)-(i+2)))%10 := by
    simpa only [C,blNext,Nat.add_assoc,Nat.reduceAdd] using
      row_ng B (L+1) (i+1) hB (by omega) hB0
  have cBackStep : carry C ((L+1)-(i+1))=
      (C (i+1)+carry C ((L+1)-(i+2)))/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      row_high C (L+1) (i+1) hC (by omega)
  have bNextDiv : (B (i+1)+carry B ((L+1)-(i+2)))/10=0 := by
    simpa only [bBackZero] using bBackStep.symm
  have cPrevious : C i=(9+(B (i+1)+carry B ((L+1)-(i+2)))/10)%10 := by
    simpa only [bNextDiv,Nat.add_zero,Nat.reduceMod] using cNine
  have smallPrevious : C i%10+
      (C i+(C (i+1)+carry C ((L+1)-(i+2)))/10)%10≤9 := by
    have emitted := row_ng C (L+1) i hC (by omega) hC0
    simp only [cli,Nat.add_zero,cBackStep] at emitted
    rw [←emitted]
    exact hsmall i (by omega)
  have smallNext : C (i+1)%10+
      (C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
    have emitted := row_ng C (L+1) (i+1) hC (by omega) hC0
    simp only [clNext,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at emitted
    rw [←emitted]
    exact hsmall (i+1) (by omega)
  have support := P196.Research.SeventeenOneNineNineFuture26.nine_nine_next_filter
    (q (i+1)) (carry B ((L+1)-(i+2))) (carry C ((L+1)-(i+2)))
    (B (i+1)) (C (i+1)) (C i) qNextLower qNextUpper bBackBit
    (row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _))
    bNext cNext cPrevious smallPrevious smallNext
  exact ⟨cNine,bBackZero,cBackOne,qlNext,qhNext,blNext,clNext,bNext,support⟩

def Q4FiveHighSuccessor (P U : Nat → Nat) (W L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  Matched P W j 4 ∧ U j=9 ∧ T j=18 ∧ R j=17 ∧
  carry U (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧
  ((Q j=14 ∧ carry R (L-(j+1))=0 ∧ B j=4 ∧
      C j=9+carry B ((L+1)-(j+1))) ∨
   (Q j=15 ∧ carry R (L-(j+1))=1 ∧ B j=5 ∧
      C j=11+carry B ((L+1)-(j+1)))) ∧
  carry U (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=1 ∧
  carry Q (j+1)=1 ∧ carry B (j+1)=0

def Q4FiveFilteredArrival (P U : Nat → Nat) (W L n : Nat) : Prop :=
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  (UpperFourLowZeroArrival P U W L (n+1) ∧
    (Q (n+1)=9 → P196.Research.FutureNineFrame.Frame Q L (n+1))) ∧
  C n=9 ∧ carry B ((L+1)-(n+1))=0 ∧ carry C ((L+1)-(n+1))=1 ∧
  carry Q (n+1)=0 ∧ carry Q (L-(n+1))=1 ∧
  carry B (n+1)=1 ∧ carry C (n+1)=0 ∧
  ((Q (n+1)=9 ∧ P196.Research.FutureNineFrame.Frame Q L (n+1)) ∨
    Q4FiveHighSuccessor P U W L (n+1))


theorem same_q4_five_filtered_existing_return_step
    (P U : Nat → Nat) (W L k finish base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (profiles : Q4ReturnProfiles P U W L k finish base) (five : base=5) :
    Q4FiveFilteredArrival P U W L (finish+1) := by
  have previous := same_q4_five_existing_return_step
    P U W L k finish base hP hU hT hR hQ hB hLW hGrowP hPU hP0
    hcU hcT hcR hcQ hcB hcC hsmall profiles five
  let n := finish+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  change Admissible L T at hT
  change Admissible L R at hR
  change Admissible L Q at hQ
  change Admissible (L+1) B at hB
  change carry Q L=1 at hcQ
  change carry B (L+1)=0 at hcB
  change carry C (L+1)=0 at hcC
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  have arrival : UpperFourLowZeroArrival P U W L (n+1) := by
    simpa only [n,Nat.add_assoc,Nat.reduceAdd] using previous.1
  have nineFrame : Q (n+1)=9 → P196.Research.FutureNineFrame.Frame Q L (n+1) := by
    simpa only [Q,R,T,n,Nat.add_assoc,Nat.reduceAdd] using previous.2
  obtain ⟨room,_pValue,_pLow,_pBack,_uLow,_tLow,_rLow,
    qLow,qBack,bLow,cLow,rows⟩ := profiles
  rcases rows with ⟨_base5,_u4,_t9,_r9,q9,_a0,_b1,_c1,split⟩ | wrong
  · have bridgeCases : (B n=9 ∧ C n=9) ∨
        (B n=14 ∧ C n=9+carry B ((L+1)-(n+1))) := by
      rcases split with ⟨_same,b14,cFormula⟩ | ⟨_after,b9,c9,_bCut,_cCut⟩
      · exact Or.inr ⟨b14,cFormula⟩
      · exact Or.inl ⟨b9,c9⟩
    have nRoom : n+1<L := by dsimp only [n]; omega
    have bridge := nine_nine_or_fourteen_future_bridge Q L n hQ hB nRoom hcQ hcB hcC
      hsmall q9 qLow qBack bLow cLow bridgeCases
    obtain ⟨cNine,bCut,cCut,qLowNext,qBackNext,bLowNext,cLowNext,bNext,support⟩ := bridge
    refine ⟨⟨arrival,nineFrame⟩,cNine,bCut,cCut,qLowNext,qBackNext,bLowNext,cLowNext,?_⟩
    by_cases qNine : Q (n+1)=9
    · exact Or.inl ⟨qNine,nineFrame qNine⟩
    · apply Or.inr
      obtain ⟨nextRoom,uLow,tLow,rLow,_uBack,_tBack,rBack,nextRows,ancestor,_fourPort⟩ := arrival
      have aBit := row_bit U L (L-((n+1)+1)) hU (Nat.sub_le _ _)
      have bBit := row_bit T L (L-((n+1)+1)) hT (Nat.sub_le _ _)
      have cBit := row_bit R L (L-((n+1)+1)) hR (Nat.sub_le _ _)
      have qLarge : 14≤Q (n+1) := by omega
      have rHigh := row_high R L (n+1) hR nRoom
      rw [rBack] at rHigh
      rcases nextRows with fourRow | sevenRow | eightRow | nineRow
      · have qEqual := fourRow.2.2.2.1
        exact False.elim (qNine qEqual)
      · obtain ⟨_u7,_tFormula,rFormula,qFormula⟩ := sevenRow
        have rUpper : R (n+1)≤11 := by omega
        have qUpper : Q (n+1)≤9 := by omega
        omega
      · obtain ⟨_u8,_tFormula,_rFormula,qFormula⟩ := eightRow
        have qUpper : Q (n+1)≤11 := by omega
        omega
      · obtain ⟨uNine,tEighteen,rFormula,qFormula,aZero⟩ := nineRow
        have bOne : carry T (L-((n+1)+1))=1 := by omega
        have rSeventeen : R (n+1)=17 := by omega
        have matched : Matched P W (n+1) 4 := by
          rcases ancestor with ⟨_lower,uFour⟩ | ⟨nextBase,bases,nextMatch,emission⟩
          · omega
          · have baseFour : nextBase=4 := by omega
            simpa only [baseFour] using nextMatch
        have uLowAfter : carry U ((n+1)+1)=0 := by
          simpa only [uNine,uLow,Nat.add_zero,Nat.reduceDiv] using row_low U (n+1)
        have tLowAfter : carry T ((n+1)+1)=1 := by
          simpa only [tEighteen,tLow,Nat.add_zero,Nat.reduceDiv] using row_low T (n+1)
        have rLowAfter : carry R ((n+1)+1)=1 := by
          simpa only [rSeventeen,rLow,Nat.add_zero,Nat.reduceDiv] using row_low R (n+1)
        have bAfterBit := row_bit B (L+1) ((L+1)-((n+1)+1)) hB (Nat.sub_le _ _)
        have cEmitted := row_ng B (L+1) (n+1) hB (by omega) hcB
        change C (n+1)=(B (n+1)+carry B (n+1))%10+
          (B (n+1)+carry B ((L+1)-((n+1)+1)))%10 at cEmitted
        have cCases : carry R (L-((n+1)+1))=0 ∨
            carry R (L-((n+1)+1))=1 := by omega
        refine ⟨matched,uNine,tEighteen,rSeventeen,aZero,bOne,?_,uLowAfter,
          tLowAfter,rLowAfter,?_,?_⟩
        · rcases cCases with cZero | cOne
          · have qFourteen : Q (n+1)=14 := by omega
            have bFour : B (n+1)=4 := by
              simpa only [qFourteen,Nat.reduceMod] using bNext
            have smallBack : 4+carry B ((L+1)-((n+1)+1))<10 := by omega
            have cFormula : C (n+1)=9+carry B ((L+1)-((n+1)+1)) := by
              simp only [bFour,bLowNext,Nat.reduceAdd,Nat.reduceMod,
                Nat.mod_eq_of_lt smallBack] at cEmitted
              omega
            exact Or.inl ⟨qFourteen,cZero,bFour,cFormula⟩
          · have qFifteen : Q (n+1)=15 := by omega
            have bFive : B (n+1)=5 := by
              simpa only [qFifteen,Nat.reduceMod] using bNext
            have smallBack : 5+carry B ((L+1)-((n+1)+1))<10 := by omega
            have cFormula : C (n+1)=11+carry B ((L+1)-((n+1)+1)) := by
              simp only [bFive,bLowNext,Nat.reduceAdd,Nat.reduceMod,
                Nat.mod_eq_of_lt smallBack] at cEmitted
              omega
            exact Or.inr ⟨qFifteen,cOne,bFive,cFormula⟩
        · have qUpper : Q (n+1)≤15 := by omega
          have step := row_low Q (n+1)
          rw [qLowNext] at step
          omega
        · have qCases : Q (n+1)=14 ∨ Q (n+1)=15 := by omega
          have step := row_low B (n+1)
          rcases qCases with q14 | q15
          · have bFour : B (n+1)=4 := by simpa only [q14,Nat.reduceMod] using bNext
            simpa only [bFour,bLowNext,Nat.reduceAdd,Nat.reduceDiv] using step
          · have bFive : B (n+1)=5 := by simpa only [q15,Nat.reduceMod] using bNext
            simpa only [bFive,bLowNext,Nat.reduceAdd,Nat.reduceDiv] using step
  · have baseNine := wrong.1
    omega

def Q4FiveFilteredFirstReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    Matched P W (finish+1) base ∧ U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish → UpperHighTRQFrame P U W L s) ∧
    Q4ReturnProfiles P U W L k finish base ∧
    (base=5 → Q4FiveFilteredArrival P U W L (finish+1))

theorem same_low111_one_q_four_five_filtered_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i)
    (hExit : OneEightLow111ExitPorts P U W L i)
    (hOne : U (i+1)=1)
    (hHigh : carry U (L-(i+2))=1) :
    ((nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      UpperHighTRQFirstReturn P U W L (i+2)) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4RefinedFirstReturn P U W L (i+2))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      Q4FiveFilteredFirstReturn P U W L (i+2)) := by
  have previous := same_low111_one_q_four_same_witness_reduction
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  refine ⟨previous,?_⟩
  intro qFour
  obtain ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles⟩ :=
    previous.2 qFour
  refine ⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles,?_⟩
  intro five
  exact same_q4_five_filtered_existing_return_step
    P U W L (i+2) finish base hP hU hT hR hQ hB hLW hGrowP hPU hP0
    hcU hcT hcR hcQ hcB hcC hsmall profiles five

#check same_q4_five_filtered_existing_return_step
#print axioms same_q4_five_filtered_existing_return_step
#check same_low111_one_q_four_five_filtered_return
#print axioms same_low111_one_q_four_five_filtered_return
end P196.Research.OneEightLow111OneFourFiveSuccessorFilter
