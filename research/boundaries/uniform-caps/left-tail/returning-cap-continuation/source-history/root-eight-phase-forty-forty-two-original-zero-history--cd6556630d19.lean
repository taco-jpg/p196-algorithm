import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyFortyTwoOriginalZeroPullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTwoFortyFourOriginalZeroPullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortySources

/-! The SAME original40 map supplies the state5 premise for the complete42 cut.
All original42/full44/full46/full48 records are retained, including the original
K7 guards. The surviving excess and deficit cells are not treated as normal.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyTwoFortyFourZeroPullback
open PhaseFortyTwoFortyFourOriginalZeroPullback
open PhaseFortyFortyTwoOriginalZeroPullback
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFortyFortyTwoOriginalZeroHistory

private theorem prior_from_earlier_rows (l x y a d e : Nat)
    (h : EarlierRows l x y a d e) : PriorOutput l a d := by
  rcases h with
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals decide

private theorem state40_balance (r : Nat) : (4+r)+1=5+r := by omega

structure OriginalZeroFortyTwoFiveRowsData
    (Q : Nat → List Nat) (C X : List Nat) : Prop where
  earlier : OriginalZeroEarlierPullbackData Q C X
  original40 : SevenPhase40Trace Q
  joint :
    ∃ (B40 C41 U : List Nat) (a d v b : Nat) (T : List Nat),
      bounded B40 ∧ bounded C41 ∧
      Q 40=2::14::B40 ∧ Q 41=10::7::C41 ∧
      C41=6::v::b::T ∧ Q 43=6::7::9::a::d::U ∧
      paddedScan B40 1 1 (4+exitCarry B40.reverse 1) 4=C41++[10] ∧
      Terminal16State (C41++[10,13]) 5 ∧
      OriginalFortyTwoCut C41 U 9 a d v b T

theorem original_k7_zero_five_earlier42_rows
    (Q : Nat → List Nat) (C X : List Nat)
    (h : OriginalZeroEarlierPullbackData Q C X)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    OriginalZeroFortyTwoFiveRowsData Q C X := by
  have hForty := (returning_phase43_seven_phase40_sources
    Q h.earlier.earlier.earlier.returning hsix hp hk7).2
  obtain ⟨C41,N42,L,M,P,V,A,U,l,x,y,a,d,h41,hCf,hCr,hNword,hN,h42,
    h42map,h43,hLword,h43all,hLState,h44,hMword,h45,hPword,hPair,
    hA,hAr,hAf,hAState,hAI,hAIr,h44map,hOld⟩ := h.joint
  obtain ⟨A39,B40,C40,h39,hA39same,hA39,hA39ne,hA39r,h40,hB40word,
    hB40,hB40ne,h41Forty,hC40same,hC40,hC40ne,hC40f,hC40r,
    h40whole,h40map,h40length,hC40lo,hC40hi,hC40five⟩ := hForty
  have hCsame : C40=C41 :=
    (List.cons.inj (List.cons.inj (h41Forty.symm.trans h41)).2).2
  have hC41 : bounded C41 := by simpa only [hCsame] using hC40
  have hFull40 : paddedScan B40 1 1 (4+exitCarry B40.reverse 1) 4=
      C41++[10] := by
    simpa only [phase40AfterFourteen,paddedScan,hCsame] using h40map
  have hState40 : Terminal16State (C41++[10,13]) 5 := by
    have hh := padded_terminal16_state B40 (C41++[10]) 1 1
      (4+exitCarry B40.reverse 1) 4 5 hB40
      (by decide) (by decide) (by decide)
      (state40_balance (exitCarry B40.reverse 1)) hFull40.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hImage41 : bounded (aligned C41 0 1) := by
    simpa only [hNword] using hN
  have hFull42 : paddedScan (aligned C41 0 1) 1 0
      (5+exitCarry (aligned C41 0 1).reverse 0) 2=(l::a::d::U)++[4] := by
    simpa only [phase42AfterFifteen,paddedScan,hNword,hLword,hOld.source_word] using h42map
  have hPrior : PriorOutput l a d :=
    prior_from_earlier_rows l x y a d (exitCarry U.reverse 0) hOld.rows
  obtain ⟨v,b,T,hNew⟩ := phase40_phase42_original_zero_pullback
    C41 U l a d hC41 hImage41 hCr hCf hState40 hPrior hFull42
  have h43nine : Q 43=6::7::9::a::d::U := by
    simpa only [hNew.target_first] using h43all
  have hNew9 : OriginalFortyTwoCut C41 U 9 a d v b T := by
    simpa only [hNew.target_first] using hNew
  exact
    { earlier := h
      original40 := hForty
      joint := ⟨B40,C41,U,a,d,v,b,T,hB40,hC41,h40,h41,hNew.source_word,
        h43nine,hFull40,hState40,hNew9⟩ }

#print axioms original_k7_zero_five_earlier42_rows
end PhaseFortyFortyTwoOriginalZeroHistory
end UniformCapLeftTailDynamics
