import P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
A new supplied-return restriction for the source-third-nine arm.
The complete original ReturnRows and ReturnInteriorAt at index two are
hypotheses; no new return, clock, selector, or width premise is added.
The original private growing_row supplier is reused by its exact canonical
module owner. Its complete type and body are unchanged in the measured
Interior successor 8b63dc3c; native acceptance remains required.
-/
namespace P196.Actual196NongrowthAdjacency.SourceNineFourthGap

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.ThreeEntryElevenReturnInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

macro "original_return_growing_row" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
    `Direct196Nongrowth.ThreeEntryElevenReturnInterior.growing_row))

/-- The same outgoing return cannot have source third nine and
source fourth in the closed interval from ten through thirteen. -/
theorem supplied_return_source_nine_fourth_gap
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) :
    S 3≤9 ∨ 14≤S 3 := by
  by_cases small : S 3≤9
  · exact Or.inl small
  · by_cases large : 14≤S 3
    · exact Or.inr large
    · have lower : 10≤S 3 := by omega
      have upper : S 3≤13 := by omega
      obtain ⟨admS,admP,admR,_admQ,_admB,width,_widthQ,
        growS,flatP,_flatR,_growQ,_flatB,mapS,mapP,_mapR,_mapQ,
        sHead,sSecond,_pHead,_pSecond,_rHead,_rSecond,_qHead,_qSecond,
        _pHigh,_rHigh,_guard,_earlierHigh,_restrictions⟩ := rows
      obtain ⟨_two,_room,spatial,_even,_prefix,_sourcePrefix,
        pLow,_pOut,_rLow,_rOut,_qLow,_pLarge,_pUpper,_rLarge,_qBound,
        _pBit,_rBit,rEquation,qEquation,_notThree,notEight,
        _fifteen,exception⟩ := event
      have sourceRoom : 3<K := by omega
      have targetRoom : 3<W := by omega
      have sourceInnerBit :=
        carry_bounded S K admS.2.2.1 (K-1-3) (by omega)
      have sourceReflected :=
        (folded_carry_transition S K 3 sourceRoom admS.2.2.2.1).2
      have sourceCutThree : carry S (K-3)=1 := by omega
      have sourceReflectedTwo :=
        (folded_carry_transition S K 2 (by omega) admS.2.2.2.1).2
      have sourceIndex : K-1-2=K-3 := by omega
      rw [sourceIndex,nine,sourceCutThree] at sourceReflectedTwo
      have sourceCutTwo : carry S (K-2)=1 := by omega
      have sourceLowTwo : carry S 2=0 := by
        change (S 1+(S 0+0)/10)/10=0
        rw [sHead,sSecond]
      have secondRow := original_return_growing_row K W S P admS
        width growS mapS 2 (by omega) (by omega)
      rw [nine,sSecond,sourceLowTwo,sourceCutTwo] at secondRow
      have pSeventeen : P 2=17 := by omega
      obtain ⟨_sum,_previous,_current,_lowTwo,sourceLowThree,
        _outer,_inner⟩ := exception pSeventeen
      change carry S 3=0 at sourceLowThree
      have thirdRow := original_return_growing_row K W S P admS
        width growS mapS 3 (by omega) sourceRoom
      rw [sourceLowThree,nine,sourceCutThree] at thirdRow
      have pSmall : P 3≤3 := by omega
      have pInnerBit :=
        carry_bounded P W admP.2.2.1 (W-1-3) (by omega)
      have pReflected :=
        (folded_carry_transition P W 3 targetRoom admP.2.2.2.1).2
      have pCutThree : carry P (W-3)=0 := by omega
      have reflectedIndex : W-1-2=W-3 := by omega
      rw [pSeventeen,reflectedIndex,pCutThree] at rEquation
      have rFourteen : R 2=14 := by omega
      have pLowThree : carry P 3=1 := by
        change (P 2+carry P 2)/10=1
        rw [pSeventeen,pLow]
      have flatThird :=
        folded_emission_no_overflow P W 3 targetRoom admP.2.2.2.1 flatP
      rw [mapP 3 targetRoom,pLowThree] at flatThird
      have rSmall : R 3≤8 := by omega
      have rInnerBit :=
        carry_bounded R W admR.2.2.1 (W-1-3) (by omega)
      have rReflected :=
        (folded_carry_transition R W 3 targetRoom admR.2.2.2.1).2
      have rCutThree : carry R (W-3)=0 := by omega
      rw [rFourteen,reflectedIndex,rCutThree] at qEquation
      have qEight : Q 2=8 := by omega
      exact False.elim (notEight qEight)

#print axioms supplied_return_source_nine_fourth_gap

end P196.Actual196NongrowthAdjacency.SourceNineFourthGap
