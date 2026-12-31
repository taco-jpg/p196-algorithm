import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDPhaseThirtySevenNoTwelvePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseTwentyEightOneZeroExclusionPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtySevenNineSourceTwelve
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenZeroPositivePredecessor
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenDoublePositivePredecessor

/-! The SAME original source11 branch selects phase37 head10.
The original phase30 small-sum relation and the existing one/zero exclusion
derive the phase27 reverse-zero port; it is not an added caller premise.
Both complete original records, the earlier/later raw records and the
conditional predecessor records are retained. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open B581Row107U9SevenDPhaseThirtySevenNoTwelvePhysical
open B581Row107U9SevenPhaseTwentyEightOneZeroExclusionPhysical
open B581DPhaseThirtyOneFifteenSixteenCut
open B581DPhaseThirtySevenNineSourceTwelve B581DPhaseThirtySevenTenSourceEleven
open B581DHeadTenSourceElevenEarlierCut
open B581DHeadTenZeroPositivePredecessor B581DHeadTenDoublePositivePredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHeadTenPredecessorsPhysical

abbrev OriginalHeadTenEarlierData (Q : Nat → List Nat) : Prop :=
  EarlierHeadTenSourceElevenData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)

abbrev OriginalHeadTenZeroPositiveData (Q : Nat → List Nat) : Prop :=
  ZeroPositivePredecessorData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)

abbrev OriginalHeadTenDoublePositiveData (Q : Nat → List Nat) : Prop :=
  DoublePositivePredecessorData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)

abbrev OriginalHeadTenPhaseThirtyData (Q : Nat → List Nat) : Prop :=
  let C := (Q 29).drop 9
  let W := (Q 31).drop 6
  ∃ v u G,
    v=exitCarry C.reverse 1 ∧ u=exitCarry G.reverse 0 ∧
    v≤1 ∧ u≤1 ∧ G=aligned C 0 1 ∧ bounded G ∧
    W.tail=(15+v)::W.tail.tail ∧
    paddedScan G 1 0 (6+v+u) 2=W.tail.tail

abbrev OriginalHeadTenZeroPositiveRows (Q : Nat → List Nat) : Prop :=
  let W := (Q 31).drop 6
  let V := (Q 33).drop 6
  let P := (Q 35).drop 6
  let Z := (Q 37).drop 6
  let q := exitCarry ((Q 21).drop 11).reverse 1
  let v := exitCarry ((Q 29).drop 9).reverse 1
  (q=0 ∧ v=0 ∧ W.tail.headD 0=15 ∧ exitCarry W.tail.tail.reverse 0=1 ∧
    V.tail.headD 0=6 ∧ exitCarry V.tail.tail.reverse 1=0 ∧
    P.tail.headD 0=9 ∧ exitCarry P.tail.tail.reverse 1=1 ∧ Z.tail.headD 0=4) ∨
  (q=1 ∧ v=1 ∧ W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=0 ∧
    V.tail.headD 0=7 ∧ exitCarry V.tail.tail.reverse 1=0 ∧
    P.tail.headD 0=11 ∧ exitCarry P.tail.tail.reverse 1=1 ∧ Z.tail.headD 0=8) ∨
  (q=1 ∧ v=1 ∧ W.tail.headD 0=16 ∧ exitCarry W.tail.tail.reverse 0=0 ∧
    V.tail.headD 0=7 ∧ exitCarry V.tail.tail.reverse 1=1 ∧
    P.tail.headD 0=12 ∧ exitCarry P.tail.tail.reverse 1=0 ∧ Z.tail.headD 0=9)

structure U9SevenDHeadTenPredecessorsCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDPhaseThirtySevenNoTwelveCutData Q
  phase27_reverse_zero : exitCarry ((Q 27).drop 9).reverse 1=0
  phase21_phase29_reverse :
    exitCarry ((Q 21).drop 11).reverse 1=exitCarry ((Q 29).drop 9).reverse 1
  phase30_following : OriginalHeadTenPhaseThirtyData Q
  tail31_bounds : 15≤((Q 31).drop 6).tail.headD 0 ∧
    ((Q 31).drop 6).tail.headD 0≤16
  head37_ten : ((Q 37).drop 6).headD 0=10
  joint : OriginalHeadTenEarlierData Q
  zero_positive :
    exitCarry ((Q 37).drop 6).tail.reverse 0=0 →
    exitCarry ((Q 39).drop 5).tail.reverse 1=1 →
    OriginalHeadTenZeroPositiveData Q
  zero_positive_rows :
    exitCarry ((Q 37).drop 6).tail.reverse 0=0 →
    exitCarry ((Q 39).drop 5).tail.reverse 1=1 →
    OriginalHeadTenZeroPositiveRows Q
  double_positive :
    exitCarry ((Q 37).drop 6).tail.reverse 0=1 →
    exitCarry ((Q 39).drop 5).tail.reverse 1=1 →
    OriginalHeadTenDoublePositiveData Q
  double_positive_original_ports :
    exitCarry ((Q 37).drop 6).tail.reverse 0=1 →
    exitCarry ((Q 39).drop 5).tail.reverse 1=1 →
    exitCarry ((Q 21).drop 11).reverse 1=1 ∧
    exitCarry ((Q 29).drop 9).reverse 1=1

structure U9SevenDHeadTenPredecessorsOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDPhaseThirtySevenNoTwelveOriginalData Q B
  phase28 : U9SevenPhaseTwentyEightOneZeroOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=11 →
      U9SevenDHeadTenPredecessorsCutData Q

theorem closing_b581_row107_u9_seven_d_head_ten_predecessors_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHeadTenPredecessorsOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_phase37_no_twelve_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hOneZero := closing_b581_row107_u9_seven_phase28_one_zero_exclusion_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2, phase28 := hOneZero.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hSourceEleven
  let W := (Q 31).drop 6
  let V := (Q 33).drop 6
  let P := (Q 35).drop 6
  let Z := (Q 37).drop 6
  let U := (Q 39).drop 5
  let T := (Q 41).drop 5
  let S := (Q 43).drop 4
  let L := (Q 45).drop 4
  let a := ((Q 40).drop 4).headD 0
  let s := exitCarry ((Q 27).drop 9).reverse 1
  have hD := hKeep.2.2.late X hThree hFourthEleven hPZero hZOne
  obtain ⟨v,u,G,hV,hU,hSmall,hUBit,hGWord,hGBound,hWWord,
    hLower,hUpper,hTail⟩ := hD.phase30_tail
  change s+v≤1 at hSmall
  have hSZero : s=0 := by
    by_cases hs : s=0
    · exact hs
    · have hsOne : s=1 := by omega
      have hvZero : v=0 := by omega
      have hActualZero : exitCarry ((Q 29).drop 9).reverse 1=0 :=
        hV.symm.trans hvZero
      exact False.elim
        (hOneZero.2.2.one_zero_impossible X hThree ⟨hsOne,hActualZero⟩)
  have hVBit : v≤1 := by omega
  have hQEqualsV :
      exitCarry ((Q 21).drop 11).reverse 1=exitCarry ((Q 29).drop 9).reverse 1 := by
    have hRelation := hOneZero.2.2.earlier.carry_relation X hThree
    change
      (exitCarry ((Q 21).drop 11).reverse 1=0 ∧
        exitCarry ((Q 29).drop 9).reverse 1=s) ∨
      (exitCarry ((Q 21).drop 11).reverse 1=1 ∧
        exitCarry ((Q 29).drop 9).reverse 1+s=1) at hRelation
    rcases hRelation with ⟨hQZero,hSame⟩|⟨hQOne,hOpposite⟩
    · rw [hSZero] at hSame
      exact hQZero.trans hSame.symm
    · have hActualOne : exitCarry ((Q 29).drop 9).reverse 1=1 := by
        simpa only [hSZero,Nat.add_zero] using hOpposite
      exact hQOne.trans hActualOne.symm
  have hWZero : W.tail=(15+v)::W.tail.tail := by
    change W.tail=(15+2*s+v)::W.tail.tail at hWWord
    simpa only [hSZero,Nat.mul_zero,Nat.add_zero] using hWWord
  have hHead31 : W.tail.headD 0=15+v := by
    simpa only [List.headD_cons] using
      (congrArg (fun A : List Nat => A.headD 0) hWZero)
  have hUpper16 : W.tail.headD 0≤16 := by
    rw [hHead31]
    omega
  have hTailZero : paddedScan G 1 0 (6+v+u) 2=W.tail.tail := by
    change paddedScan G 1 0 (6+2*s+v+u) 2=W.tail.tail at hTail
    simpa only [hSZero,Nat.mul_zero,Nat.add_zero] using hTail
  have hThirty : OriginalHeadTenPhaseThirtyData Q :=
    ⟨v,u,G,hV,hU,hVBit,hUBit,hGWord,hGBound,hWZero,hTailZero⟩
  have hEarly := phase31_fifteen_sixteen_phase37_nine_ten W V P Z
    hD.earlier.earlier.refined hLower hUpper16
  have hSEleven : S.headD 0=11 := hSourceEleven
  have hTen : Z.headD 0=10 := by
    rcases hEarly.head37_cases with hNine|hTen
    · have hNineData := phase37_head_nine_source_twelve Z U T S L a
        hD.earlier.complete hNine hD.earlier.source_nine_excluded
      have hBad : (11 : Nat)=12 := hSEleven.symm.trans hNineData.head43
      exact False.elim ((by decide : ¬((11 : Nat)=12)) hBad)
    · exact hTen
  have hLate := phase37_head_ten_source_eleven Z U T S L a
    hD.earlier.complete hTen hSEleven
  have hJoint := phase37_ten_source_eleven_earlier_restriction
    W V P Z U T S L a hEarly hLate
  have hZeroPositive :
      exitCarry Z.tail.reverse 0=0 → exitCarry U.tail.reverse 1=1 →
      ZeroPositivePredecessorData W V P Z U T S L a :=
    fun hz hu => phase37_ten_zero_positive_predecessor W V P Z U T S L a hJoint hz hu
  have hDoublePositive :
      exitCarry Z.tail.reverse 0=1 → exitCarry U.tail.reverse 1=1 →
      DoublePositivePredecessorData W V P Z U T S L a :=
    fun hz hu => phase37_ten_double_positive_predecessor W V P Z U T S L a hJoint hz hu
  refine
    { earlier := hD
      phase27_reverse_zero := hSZero
      phase21_phase29_reverse := hQEqualsV
      phase30_following := hThirty
      tail31_bounds := ⟨hLower,hUpper16⟩
      head37_ten := hTen
      joint := hJoint
      zero_positive := hZeroPositive
      zero_positive_rows := ?_
      double_positive := hDoublePositive
      double_positive_original_ports := ?_ }
  · intro hz hu
    have hRows := (hZeroPositive hz hu).correlated_predecessors
    rcases hRows with hA|hB|hC
    · have hvZero : v=0 := by
        have hEqual : 15+v=15 := hHead31.symm.trans hA.1
        omega
      have hActualZero : exitCarry ((Q 29).drop 9).reverse 1=0 :=
        hV.symm.trans hvZero
      exact Or.inl ⟨hQEqualsV.trans hActualZero,hActualZero,hA⟩
    · have hvOne : v=1 := by
        have hEqual : 15+v=16 := hHead31.symm.trans hB.1
        omega
      have hActualOne : exitCarry ((Q 29).drop 9).reverse 1=1 :=
        hV.symm.trans hvOne
      exact Or.inr (Or.inl ⟨hQEqualsV.trans hActualOne,hActualOne,hB⟩)
    · have hvOne : v=1 := by
        have hEqual : 15+v=16 := hHead31.symm.trans hC.1
        omega
      have hActualOne : exitCarry ((Q 29).drop 9).reverse 1=1 :=
        hV.symm.trans hvOne
      exact Or.inr (Or.inr ⟨hQEqualsV.trans hActualOne,hActualOne,hC⟩)
  · intro hz hu
    have hDouble := hDoublePositive hz hu
    have hvOne : v=1 := by
      have hEqual : 15+v=16 := hHead31.symm.trans hDouble.head31
      omega
    have hActualOne : exitCarry ((Q 29).drop 9).reverse 1=1 :=
      hV.symm.trans hvOne
    exact ⟨hQEqualsV.trans hActualOne,hActualOne⟩

end B581Row107U9SevenDHeadTenPredecessorsPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHeadTenPredecessorsPhysical.closing_b581_row107_u9_seven_d_head_ten_predecessors_physical
