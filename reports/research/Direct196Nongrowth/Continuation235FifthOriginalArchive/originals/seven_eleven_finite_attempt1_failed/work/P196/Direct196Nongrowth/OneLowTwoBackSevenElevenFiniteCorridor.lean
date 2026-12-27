import P196.Direct196Nongrowth.OneLowTwoBackSevenElevenReturn
import P196.Direct196Nongrowth.OneLowTwoBackNineEndpointCorridor

/-! Complete original32 parent and same-selected finite departure after its
controlled return. The earlier departure and all unhandled parent arms remain;
the returned finite witness uses only the existing corridor endpoint. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackSevenElevenFiniteCorridor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
open P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine
open P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance
open P196.Direct196Nongrowth.OneLowTwoBackSevenFourReturn
open P196.Direct196Nongrowth.OneLowTwoBackSevenNineTenReturn
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen
open P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows
open P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore
open P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
open P196.Direct196Nongrowth.OneLowTwoBackSevenElevenReturn
open P196.Direct196Nongrowth.OneLowTwoBackNineEndpointCorridor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def SevenElevenFiniteReturn
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  SevenElevenControlledReturn e u E L start (i+6) selected ∧
  (
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ∃ laterStop laterBase, (i+10)≤laterStop ∧ laterStop≤selected ∧ (laterBase=1 ∨ laterBase=8) ∧ Frame e u E L laterStop laterBase ∧
      u laterStop≠9 ∧ (∀ k, (i+10)≤k → k<laterStop → u k=9) ∧
      (u laterStop=4 ∨ u laterStop=6 ∨ u laterStop=8) ∧
      (laterBase=8 → u laterStop=8) ∧ (laterStop=selected → u laterStop=8) ∧
      (laterStop<selected → Q laterStop=9) ∧
      BoundaryRows (u laterStop) (T laterStop) (R laterStop) (Q laterStop)
        (carry u (L-(laterStop+1))) (carry T (L-(laterStop+1))) (carry R (L-(laterStop+1))) ∧
      laterStop<E ∧ (selected=E → laterStop<selected) ∧
      selected-laterStop≤selected-(i+10) ∧
      selected-laterStop<selected-(i+6) ∧ selected-laterStop<selected-i ∧
      (laterBase=8 → SevenElevenSelectedProgress e u E L start laterStop selected))

def SevenElevenFiniteSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  let Q := MirroredThirdRow u L
  SevenElevenSelectedProgress e u E L start i selected ∧
  (SevenElevenControlledReturn e u E L start (i+6) selected →
    SevenElevenFiniteReturn e u E L start i selected) ∧
  (i+3<selected → u (i+2)=7 → u (i+5)=10 → i+6<selected → u (i+7)=11 →
    u 1=7 →
      ((i+8=selected ∧ (Q (i+8)=10 ∨ Q (i+8)=11 ∨ Q (i+8)=14)) ∨
        SevenElevenFiniteReturn e u E L start i selected))

private theorem six_plus_four (i : Nat) : (i+6)+4=i+10 := by omega

private theorem six_plus_two (i : Nat) : ((i+6)+1)+1=i+8 := by omega

private theorem start_before_return
    (start i j : Nat) (hStart : start≤i) (hAfter : i+10≤j) :
    start≤j := by omega

private theorem returned_departure_rank
    (i selected j : Nat) (hAfter : i+10≤j) (hBefore : j≤selected) :
    selected-j≤selected-(i+10) ∧
    selected-j<selected-(i+6) ∧ selected-j<selected-i := by
  omega

private theorem controlled_return_has_finite_departure
    (e u : Nat → Nat) (E L start i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFirst : u 0=1) (hStart : start≤i) (hSelectedL : selected<L)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hReturn : SevenElevenControlledReturn e u E L start (i+6) selected) :
    SevenElevenFiniteReturn e u E L start i selected := by
  have hSaved := hReturn
  obtain ⟨_hRoom,_hStartAt,hBefore,_hOldRank,hFrameAt,_hPosition⟩ := hReturn
  have hIndex : (i+6)+4=i+10 := six_plus_four i
  have hFrame : Frame e u E L (i+10) 8 := by
    rw [← hIndex]
    exact hFrameAt
  have hReturnedBefore : i+10≤selected := by
    rw [← hIndex]
    exact hBefore
  have hSelectedLe : selected≤E := by omega
  have hPrefixAt : ∀ j, i+10≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9 := by
    intro j hj hStrict
    exact hPrefix j (start_before_return start i j hStart hj) hStrict
  have hFinite := first_non_nine_same_selected_or_endpoint e u E L (i+10) selected
    he hu hEL heg heu (by omega) hReturnedBefore hSelectedLe hFirst
    hU0 hT0 hR0 hFrame hPrefixAt hExit
  obtain ⟨j,b,hAfter,hJSelected,hBase,hFrameJ,hNot,hNinePrefix,hValues,
    hBaseEight,hSelectedEight,hStrictQ,hRows,hInterior,hEndpointStrict⟩ := hFinite
  have hRank := returned_departure_rank i selected j hAfter hJSelected
  have hRestart : b=8 → SevenElevenSelectedProgress e u E L start j selected := by
    intro hBaseIsEight
    have hEight : u j=8 := hBaseEight hBaseIsEight
    have hFrameEight : Frame e u E L j 8 := by
      rw [← hBaseIsEight]
      exact hFrameJ
    obtain ⟨hPrevious,hMatched,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hFrameEight
    exact selected_eight_three_seven_eleven_return e u E L start j selected
      he hu hEL heg heu (by omega) hInterior hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
      hPrevious hMatched hEight hFirst (start_before_return start i j hStart hAfter)
      hJSelected hSelectedL hExit hPrefix
  exact ⟨hSaved,j,b,hAfter,hJSelected,hBase,hFrameJ,hNot,hNinePrefix,hValues,
    hBaseEight,hSelectedEight,hStrictQ,hRows,hInterior,hEndpointStrict,
    hRank.1,hRank.2.1,hRank.2.2,hRestart⟩

theorem selected_eight_three_seven_eleven_finite_corridor






    (e u : Nat → Nat) (E L start i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hMatched : carry e i=carry e (E-(i-1)))
    (hEight : u i=8)
    (hFirst : u 0=1)
    (hStart : start≤i) (hBetween : i≤selected) (hSelectedL : selected<L)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    SevenElevenFiniteSelectedProgress e u E L start i selected := by
  have hParent := selected_eight_three_seven_eleven_return e u E L start i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hMatched hEight hFirst hStart hBetween hSelectedL hExit hPrefix
  have hFinite : SevenElevenControlledReturn e u E L start (i+6) selected →
      SevenElevenFiniteReturn e u E L start i selected := by
    intro hReturn
    exact controlled_return_has_finite_departure e u E L start i selected
      he hu hEL heg heu hU0 hT0 hR0 hFirst hStart hSelectedL hExit hPrefix hReturn
  refine ⟨hParent,hFinite,?_⟩
  intro hkBefore hSeven hTen hsBefore hEleven hSecond
  have hOriginal := (hParent.2 hkBefore hSeven hTen hsBefore hEleven).2 hSecond
  rcases hOriginal.2 with hEqual | hReturn
  · have hIndex : ((i+6)+1)+1=i+8 := six_plus_two i
    have hEqualAt : i+8=selected := hIndex.symm.trans hEqual.1
    have hExitAt : MirroredThirdRow u L (i+8)=10 ∨
        MirroredThirdRow u L (i+8)=11 ∨ MirroredThirdRow u L (i+8)=14 := by
      rw [← hIndex]
      exact hEqual.2
    exact Or.inl ⟨hEqualAt,hExitAt⟩
  · exact Or.inr (hFinite hReturn)

end P196.Direct196Nongrowth.OneLowTwoBackSevenElevenFiniteCorridor
