import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZeroEarlier

/-!
SOURCE_ONLY_UNCOMPILED.
Use the SAME C12 three-flat predecessor history at coefficients3/4/5.
A3=A4=8 forces the real first predecessor's ordinary fifth inlet1 and
reflected fifth inlet0, excluding A5=0 while preserving the nine wrap.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeEightFifth

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
open P196.Research.Actual196OuterTenReturnThirdColumns
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNine
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshPredecessor
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshTwoPrior
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshGrowing
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
open Actual196OneGrowthFirstHitSeventeenRestriction
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeEndpoint
open NormalizationBridge
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeAlias
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSmallEndpoint

open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeResidual

open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeTerminalGuard
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZero
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZeroEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

def TenLowThreeEightFifthAt (a : Nat) : Prop :=
  let M := ActualWidth a
  let Bpre := ActualColumns (a-1)
  let Cpre := ActualColumns (a-2)
  let Dpre := ActualColumns (a-3)
  6≤M ∧
  Bpre 3=3 ∧ Cpre 3=11 ∧ Dpre 3=15 ∧
  carry Bpre 4=0 ∧ carry Cpre 4=1 ∧ carry Dpre 4=1 ∧
  carry Bpre (M-4)=1 ∧ carry Cpre (M-4)=1 ∧ carry Dpre (M-4)=0 ∧
  Bpre 4=14 ∧ Cpre 4=16 ∧ Dpre 4=7 ∧
  carry Bpre 5=1 ∧ carry Cpre 5=1 ∧ carry Dpre 5=0 ∧
  carry Bpre (M-5)=0 ∧ carry Cpre (M-5)=1 ∧ carry Dpre (M-5)=1 ∧
  1≤ActualColumns a 5 ∧
  Bpre 5+carry Bpre (M-6)≤9 ∧ carry Bpre (M-6)≤1 ∧
  ActualColumns a 5=(Bpre 5+1)%10+(Bpre 5+carry Bpre (M-6))%10 ∧
  ((Bpre 5=9 ∧ carry Bpre (M-6)=0 ∧ ActualColumns a 5=9) ∨
   (Bpre 5≤8 ∧ ActualColumns a 5=2*(Bpre 5)+1+carry Bpre (M-6)))



theorem same_ten_low_three_eight_fifth
    (a s r W : Nat)
    (fresh : TenFreshNineFourthAt a s r W)
    (low : TenFreshLowHistoryAt a s r W 1)
    (aEight : ActualColumns a 3=8)
    (aFourEight : ActualColumns a 4=8) :
    TenFreshNineFourthAt a s r W ∧
    TenFreshLowHistoryAt a s r W 1 ∧
    TenLowThreeEightFifthAt a := by
  have savedLow := low
  have five := fresh.1.1.2.1
  obtain ⟨_held,_past,_clock,_bitBound,currentThird,
    d,e,f,h,history,current,firstStep,secondStep,thirdStep⟩ := low
  let M := ActualWidth a
  let Bpre := columnSum e M
  let Cpre := columnSum f M
  let Dpre := columnSum h M
  change 5≤M at five
  have currentAd : Admissible M (columnSum d M) :=
    canonical_admissible _ _ _ history.current
  have bAd : Admissible M Bpre :=
    canonical_admissible _ _ _ history.first
  have cAd : Admissible M Cpre :=
    canonical_admissible _ _ _ history.second
  have dAd : Admissible M Dpre :=
    canonical_admissible _ _ _ history.third
  have six : 6≤M := by
    by_cases room : 6≤M
    · exact room
    · have widthFive : M=5 := by omega
      have center : 2=M-1-2 := by omega
      have parity := currentAd.2.2.2.2 2 (by omega) center
      have sameTwo := current.2.2.1 2 (by omega)
      change columnSum d M 2=ActualColumns a 2 at sameTwo
      omega
  have roomThree : 3<M := by omega
  have roomFour : 4<M := by omega
  have roomFive : 5<M := by omega
  have bLow : carry Bpre 3=1 := history.first_lower.2.2
  have cLow : carry Cpre 3=0 := history.second_lower.2.2
  have dLow : carry Dpre 3=1 := history.third_lower.2.2
  have bHigh : carry Bpre (M-3)=0 := by
    simpa only [Nat.sub_self] using history.first_reverse.2.2
  have cHigh : carry Cpre (M-3)=1 := history.second_reverse.2.2
  have dHigh : carry Dpre (M-3)=1 := history.third_reverse.2.2
  have aThreeSame := current.2.2.1 3 roomThree
  have aFourSame := current.2.2.1 4 roomFour
  have aFiveSame := current.2.2.1 5 roomFive
  obtain ⟨b3Bound,b3LowBound,b3HighBound,b4LowBound,b4HighBound,
    b3Ord,b3Ref,b3Emit⟩ :=
    actual_flat_cell Bpre M 3 (columnSum d M 3) bAd roomThree
      history.first_mode (history.first_columns 3 roomThree)
  obtain ⟨c3Bound,c3LowBound,c3HighBound,c4LowBound,c4HighBound,
    c3Ord,c3Ref,c3Emit⟩ :=
    actual_flat_cell Cpre M 3 (Bpre 3) cAd roomThree
      history.second_mode (history.second_columns 3 roomThree)
  obtain ⟨d3Bound,d3LowBound,d3HighBound,d4LowBound,d4HighBound,
    d3Ord,d3Ref,d3Emit⟩ :=
    actual_flat_cell Dpre M 3 (Cpre 3) dAd roomThree
      history.third_mode (history.third_columns 3 roomThree)
  have bThree : Bpre 3=3 := by omega
  have bOrdFour : carry Bpre 4=0 := by omega
  have bRefFour : carry Bpre (M-4)=1 := by omega
  have cThree : Cpre 3=11 := by omega
  have cOrdFour : carry Cpre 4=1 := by omega
  have cRefFour : carry Cpre (M-4)=1 := by omega
  have dThree : Dpre 3=15 := by omega
  have dOrdFour : carry Dpre 4=1 := by omega
  have dRefFour : carry Dpre (M-4)=0 := by omega
  obtain ⟨b4Bound,b4LowBound',b4HighBound',b5LowBound,b5HighBound,
    b4Ord,b4Ref,b4Emit⟩ :=
    actual_flat_cell Bpre M 4 (columnSum d M 4) bAd roomFour
      history.first_mode (history.first_columns 4 roomFour)
  obtain ⟨c4Bound,c4LowBound',c4HighBound',c5LowBound,c5HighBound,
    c4Ord,c4Ref,c4Emit⟩ :=
    actual_flat_cell Cpre M 4 (Bpre 4) cAd roomFour
      history.second_mode (history.second_columns 4 roomFour)
  obtain ⟨d4Bound,d4LowBound',d4HighBound',d5LowBound,d5HighBound,
    d4Ord,d4Ref,d4Emit⟩ :=
    actual_flat_cell Dpre M 4 (Cpre 4) dAd roomFour
      history.third_mode (history.third_columns 4 roomFour)
  have bFour : Bpre 4=14 := by omega
  have bOrdFive : carry Bpre 5=1 := by omega
  have bRefFive : carry Bpre (M-5)=0 := by omega
  have cFour : Cpre 4=16 := by omega
  have cOrdFive : carry Cpre 5=1 := by omega
  have cRefFive : carry Cpre (M-5)=1 := by omega
  have dFour : Dpre 4=7 := by omega
  have dOrdFive : carry Dpre 5=0 := by omega
  have dRefFive : carry Dpre (M-5)=1 := by omega
  obtain ⟨b5Bound,b5LowBound',b5HighBound',b6LowBound,b6HighBound,
    b5Ord,b5Ref,b5Emit⟩ :=
    actual_flat_cell Bpre M 5 (columnSum d M 5) bAd roomFive
      history.first_mode (history.first_columns 5 roomFive)
  have fifthBound : Bpre 5+carry Bpre (M-6)≤9 := by omega
  have nextBit : carry Bpre (M-6)≤1 := by omega
  have fifthEmission :
      ActualColumns a 5=(Bpre 5+1)%10+
        (Bpre 5+carry Bpre (M-6))%10 := by omega
  have fifthModes :
      (Bpre 5=9 ∧ carry Bpre (M-6)=0 ∧ ActualColumns a 5=9) ∨
      (Bpre 5≤8 ∧
        ActualColumns a 5=2*(Bpre 5)+1+carry Bpre (M-6)) := by
    by_cases nine : Bpre 5=9
    · exact Or.inl ⟨nine,by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  have positive : 1≤ActualColumns a 5 := by
    rcases fifthModes with ⟨_nine,_cut,value⟩ | ⟨_small,value⟩
    · omega
    · omega
  have result :
      6≤M ∧
      Bpre 3=3 ∧ Cpre 3=11 ∧ Dpre 3=15 ∧
      carry Bpre 4=0 ∧ carry Cpre 4=1 ∧ carry Dpre 4=1 ∧
      carry Bpre (M-4)=1 ∧ carry Cpre (M-4)=1 ∧ carry Dpre (M-4)=0 ∧
      Bpre 4=14 ∧ Cpre 4=16 ∧ Dpre 4=7 ∧
      carry Bpre 5=1 ∧ carry Cpre 5=1 ∧ carry Dpre 5=0 ∧
      carry Bpre (M-5)=0 ∧ carry Cpre (M-5)=1 ∧ carry Dpre (M-5)=1 ∧
      1≤ActualColumns a 5 ∧
      Bpre 5+carry Bpre (M-6)≤9 ∧ carry Bpre (M-6)≤1 ∧
      ActualColumns a 5=(Bpre 5+1)%10+(Bpre 5+carry Bpre (M-6))%10 ∧
      ((Bpre 5=9 ∧ carry Bpre (M-6)=0 ∧ ActualColumns a 5=9) ∨
       (Bpre 5≤8 ∧ ActualColumns a 5=2*(Bpre 5)+1+carry Bpre (M-6))) :=
    ⟨six,bThree,cThree,dThree,bOrdFour,cOrdFour,dOrdFour,
      bRefFour,cRefFour,dRefFour,bFour,cFour,dFour,
      bOrdFive,cOrdFive,dOrdFive,bRefFive,cRefFive,dRefFive,
      positive,fifthBound,nextBit,fifthEmission,fifthModes⟩
  have bThreeSame := firstStep.2.1.2.2.1 3 roomThree
  have bFourSame := firstStep.2.1.2.2.1 4 roomFour
  have bFiveSame := firstStep.2.1.2.2.1 5 roomFive
  have bOrdFourSame := firstStep.2.1.2.2.2 (4) (by omega)
  have bOrdFiveSame := firstStep.2.1.2.2.2 (5) (by omega)
  have bRefFourSame := firstStep.2.1.2.2.2 (M-4) (by omega)
  have bRefFiveSame := firstStep.2.1.2.2.2 (M-5) (by omega)
  have bRefSixSame := firstStep.2.1.2.2.2 (M-6) (by omega)
  have cThreeSame := secondStep.2.1.2.2.1 3 roomThree
  have cFourSame := secondStep.2.1.2.2.1 4 roomFour
  have cOrdFourSame := secondStep.2.1.2.2.2 (4) (by omega)
  have cOrdFiveSame := secondStep.2.1.2.2.2 (5) (by omega)
  have cRefFourSame := secondStep.2.1.2.2.2 (M-4) (by omega)
  have cRefFiveSame := secondStep.2.1.2.2.2 (M-5) (by omega)
  have dThreeSame := thirdStep.2.1.2.2.1 3 roomThree
  have dFourSame := thirdStep.2.1.2.2.1 4 roomFour
  have dOrdFourSame := thirdStep.2.1.2.2.2 (4) (by omega)
  have dOrdFiveSame := thirdStep.2.1.2.2.2 (5) (by omega)
  have dRefFourSame := thirdStep.2.1.2.2.2 (M-4) (by omega)
  have dRefFiveSame := thirdStep.2.1.2.2.2 (M-5) (by omega)
  change Bpre 3=ActualColumns (a-1) 3 at bThreeSame
  change Bpre 4=ActualColumns (a-1) 4 at bFourSame
  change Bpre 5=ActualColumns (a-1) 5 at bFiveSame
  change carry Bpre (4)=carry (ActualColumns (a-1)) (4) at bOrdFourSame
  change carry Bpre (5)=carry (ActualColumns (a-1)) (5) at bOrdFiveSame
  change carry Bpre (M-4)=carry (ActualColumns (a-1)) (M-4) at bRefFourSame
  change carry Bpre (M-5)=carry (ActualColumns (a-1)) (M-5) at bRefFiveSame
  change carry Bpre (M-6)=carry (ActualColumns (a-1)) (M-6) at bRefSixSame
  change Cpre 3=ActualColumns (a-2) 3 at cThreeSame
  change Cpre 4=ActualColumns (a-2) 4 at cFourSame
  change carry Cpre (4)=carry (ActualColumns (a-2)) (4) at cOrdFourSame
  change carry Cpre (5)=carry (ActualColumns (a-2)) (5) at cOrdFiveSame
  change carry Cpre (M-4)=carry (ActualColumns (a-2)) (M-4) at cRefFourSame
  change carry Cpre (M-5)=carry (ActualColumns (a-2)) (M-5) at cRefFiveSame
  change Dpre 3=ActualColumns (a-3) 3 at dThreeSame
  change Dpre 4=ActualColumns (a-3) 4 at dFourSame
  change carry Dpre (4)=carry (ActualColumns (a-3)) (4) at dOrdFourSame
  change carry Dpre (5)=carry (ActualColumns (a-3)) (5) at dOrdFiveSame
  change carry Dpre (M-4)=carry (ActualColumns (a-3)) (M-4) at dRefFourSame
  change carry Dpre (M-5)=carry (ActualColumns (a-3)) (M-5) at dRefFiveSame
  rw [bThreeSame,bFourSame,bFiveSame,bOrdFourSame,bOrdFiveSame,bRefFourSame,bRefFiveSame,bRefSixSame,cThreeSame,cFourSame,cOrdFourSame,cOrdFiveSame,cRefFourSame,cRefFiveSame,dThreeSame,dFourSame,dOrdFourSame,dOrdFiveSame,dRefFourSame,dRefFiveSame ] at result
  exact ⟨fresh,savedLow,result⟩

def TenLowThreeEightFifthDataAt
    (a s r W L i : Nat) (Q B : Nat → Nat) : Prop :=
  TenLowThreeNineZeroEarlierAt a s r W L i Q B ∧
  (ActualColumns a 3=8 → ActualColumns a 4=8 → TenLowThreeEightFifthAt a)

theorem same_supplied_ten_low_three_eight_fifth
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (held : TenLowThreeNineZeroEarlierAt a s r W L i Q B) :
    TenLowThreeEightFifthDataAt a s r W L i Q B := by
  refine ⟨held,?_⟩
  intro aEight aFourEight
  have residual := held.1.1.1
  have endpoint := residual.1.1
  have inputs := endpoint.1.1.1.1
  exact (same_ten_low_three_eight_fifth a s r W
    inputs.1 inputs.2.1 aEight aFourEight).2.2

theorem same_supplied_ten_low_three_eight_fifth_nonzero
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (held : TenLowThreeNineZeroEarlierAt a s r W L i Q B)
    (aEight : ActualColumns a 3=8)
    (aFourEight : ActualColumns a 4=8) :
    TenLowThreeEightFifthDataAt a s r W L i Q B ∧
    ActualColumns a 5≠0 := by
  have joined := same_supplied_ten_low_three_eight_fifth
    a s r W L i Q B held
  have ports := joined.2 aEight aFourEight
  have positive := ports.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨joined,?_⟩
  intro zero
  omega

def CountOneTenLowThreeEightFifthData
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  ∃ r count : Nat,
    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit) ∧
          (ActualColumns a 2=3 →
            TenLowThreeEightFifthDataAt a s r W L i (columnSum g W) (columnSum e L)))


theorem refine_supplied_count_one_ten_low_three_eight_fifth
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenLowThreeNineZeroEarlierData t L W d e g) :
    CountOneTenLowThreeNineZeroEarlierData t L W d e g ∧
      CountOneTenLowThreeEightFifthData t L W d e g := by
  refine ⟨held,?_⟩
  obtain ⟨r,count,whole,interior,history,enriched⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨i,event,fourteen,ten,four,two⟩ := enriched one
  refine ⟨i,event,fourteen,ten,four,?_⟩
  intro s entry atTwo
  obtain ⟨columns,past,fresh⟩ := two s entry atTwo
  refine ⟨columns,past,?_⟩
  intro a origin
  obtain ⟨nine,previous,twoPrior,growing,low,endpoint⟩ := fresh a origin
  refine ⟨nine,previous,twoPrior,growing,low,?_⟩
  intro third
  exact same_supplied_ten_low_three_eight_fifth a s r W L i
    (columnSum g W) (columnSum e L) (endpoint third)

theorem refine_supplied_c12_ten_low_three_eight_fifth
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
      CountOneTenLowThreeEndpointData t L W d e g ∧
      CountOneTenLowThreeSmallEndpointData t L W d e g ∧
      CountOneTenLowThreeResidualData t L W d e g ∧
      CountOneTenLowThreeTerminalGuardData t L W d e g ∧
      CountOneTenLowThreeNineZeroData t L W d e g ∧
      CountOneTenLowThreeNineZeroEarlierData t L W d e g ∧
      CountOneTenLowThreeEightFifthData t L W d e g := by
  have prior := refine_supplied_c12_ten_low_three_nine_zero_earlier
    t L W d e g held
  have refined := refine_supplied_count_one_ten_low_three_eight_fifth
    t L W d e g prior.2.2.2.2.2.2
  exact ⟨held,prior.2.1,prior.2.2.1,prior.2.2.2.1,
    prior.2.2.2.2.1,prior.2.2.2.2.2.1,refined.1,refined.2⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeEightFifth
