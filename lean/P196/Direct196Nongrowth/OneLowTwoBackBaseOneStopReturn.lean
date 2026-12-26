import P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
import P196.Direct196Nongrowth.OneLowTwoBackOddSevenCorridor

/- A retained base-one stop is refined only through existing public suppliers.
   The possible ancestor-endpoint collision is explicit. -/

namespace P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
open P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenCorridor
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def BaseOneFourComplete
    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=
  let j := currentStop+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (currentStop<selected ∧ selected<L ∧
      (∀ k, currentStop≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L currentStop ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))

def BaseOneCorridorComplete
    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=
  (((let j := currentStop+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (currentStop<selected ∧ selected<L ∧
      (∀ k, currentStop≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L currentStop ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (currentStop+1)=4 → OddFourFourNineProgress e u E L currentStop selected)) ∧
  (u (currentStop+1)=7 → OddSevenFollowing e u E L currentStop selected) ∧
  (currentStop+1<selected → u (currentStop+1)=8 → OddEightFollowing e u E L currentStop selected)) ∧
  (u (currentStop+1)=7 → u (currentStop+2)=7 → OddSevenFourBridge e u E L (currentStop+2) selected)

def BaseOnePairedReturn
    (e u : Nat → Nat) (E L origin currentStop selected : Nat) : Prop :=
  OddSevenFourBridge e u E L (currentStop+2) selected ∧
  FourReturnCorridor e u E L (currentStop+3) selected ∧
  ∃ pairedN,
    BelowAncestorPairedStop e u E L (currentStop+4) selected pairedN ∧
    selected-(currentStop+4+2*pairedN+1)<selected-currentStop ∧
    selected-(currentStop+4+2*pairedN+1)<selected-origin

def BaseOneStopProfile
    (e u : Nat → Nat) (E L origin currentStop selected : Nat) : Prop :=
  u currentStop≠6 ∧
  ((currentStop<selected ∧
      (u currentStop=4 ∨
        (u currentStop=8 ∧ currentStop+1=E ∧ selected=E ∧ u 1=8))) ∨
    (currentStop=selected ∧ u currentStop=8 ∧
      (MirroredThirdRow u L selected=10 ∨
       MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14))) ∧
  (u 1=7 → currentStop<selected → u currentStop=4) ∧
  (u currentStop=4 → BaseOneFourComplete e u E L currentStop selected) ∧
  (selected<E → u currentStop=4 →
    BaseOneCorridorComplete e u E L currentStop selected) ∧
  (selected<E → u currentStop=4 →
    u (currentStop+1)=7 → u (currentStop+2)=7 →
    currentStop+3<selected → u (currentStop+3)=4 →
    BaseOnePairedReturn e u E L origin currentStop selected)

private theorem successor_selected_cover
    (Q : Nat → Nat) (currentStop selected : Nat)
    (hBefore : currentStop<selected)
    (hPrefix : ∀ v, currentStop≤v → v<selected → Q v=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    Q (currentStop+1)=9 ∨ Q (currentStop+1)=10 ∨
      Q (currentStop+1)=11 ∨ Q (currentStop+1)=14 := by
  by_cases hStrict : currentStop+1<selected
  · exact Or.inl (hPrefix (currentStop+1) (Nat.le_succ currentStop) hStrict)
  · have hEqual : currentStop+1=selected := by omega
    rw [hEqual]
    exact Or.inr hExit

private theorem eight_successor_collision
    (u : Nat → Nat) (E L currentStop selected : Nat)
    (hu : Admissible L u) (hEL : L=E+1)
    (hCurrent : currentStop<E) (hBefore : currentStop<selected)
    (hSelected : selected<L) (hNoRoom : ¬currentStop+1<E)
    (hEight : u currentStop=8) :
    currentStop+1=E ∧ selected=E ∧ u 1=8 := by
  have hBoundary : currentStop+1=E := by omega
  have hSelectedEqual : selected=E := by omega
  have hCurrentL : currentStop<L := by omega
  have hIndex : L-1-currentStop=1 := by omega
  have hMirror := hu.2.2.2.1 currentStop hCurrentL
  rw [hIndex] at hMirror
  exact ⟨hBoundary,hSelectedEqual,hMirror.symm.trans hEight⟩

private theorem four_is_strict
    (v currentStop selected : Nat) (hLe : currentStop≤selected)
    (hEqual : currentStop=selected → v=8) (hFour : v=4) :
    currentStop<selected := by
  by_cases hSame : currentStop=selected
  · have hEight : v=8 := hEqual hSame
    omega
  · omega

private theorem three_cursor (currentStop : Nat) :
    (currentStop+2)+1=currentStop+3 := by omega

private theorem four_cursor (currentStop : Nat) :
    (currentStop+3)+1=currentStop+4 := by omega

private theorem stop_rank_below_origin
    (origin currentStop selected pairedN : Nat)
    (hOrigin : origin<currentStop)
    (hStop : currentStop+4+2*pairedN+1≤selected) :
    selected-(currentStop+4+2*pairedN+1)<selected-currentStop ∧
    selected-(currentStop+4+2*pairedN+1)<selected-origin := by
  omega

private theorem paired_return_from_complete
    (e u : Nat → Nat) (E L origin currentStop selected : Nat)
    (hOrigin : origin<currentStop)
    (hComplete : BaseOneCorridorComplete e u E L currentStop selected)
    (hFirstSeven : u (currentStop+1)=7)
    (hSecondSeven : u (currentStop+2)=7)
    (hStrict : currentStop+3<selected) (hFour : u (currentStop+3)=4) :
    BaseOnePairedReturn e u E L origin currentStop selected := by
  have hBridge : OddSevenFourBridge e u E L (currentStop+2) selected :=
    hComplete.2 hFirstSeven hSecondSeven
  have hReturnAt : ((currentStop+2)+1)<selected →
      u ((currentStop+2)+1)=4 →
      FourReturnCorridor e u E L ((currentStop+2)+1) selected :=
    hBridge.2.2.2.2.2.2.2
  rw [three_cursor currentStop] at hReturnAt
  have hReturn : FourReturnCorridor e u E L (currentStop+3) selected :=
    hReturnAt hStrict hFour
  obtain ⟨pairedN,hStop,_hSupplierRank⟩ := hReturn.2.2.2.2.2.2.2
  have hStopAt : BelowAncestorPairedStop e u E L ((currentStop+3)+1)
      selected pairedN := hStop
  rw [four_cursor currentStop] at hStopAt
  have hStopLe : currentStop+4+2*pairedN+1≤selected := hStopAt.2.1
  obtain ⟨hCurrentRank,hOriginRank⟩ :=
    stop_rank_below_origin origin currentStop selected pairedN hOrigin hStopLe
  exact ⟨hBridge,hReturn,pairedN,hStopAt,hCurrentRank,hOriginRank⟩

theorem selected_base_one_stop_return
    (e u : Nat → Nat) (E L origin currentStop selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hCurrent0 : 0<currentStop) (hCurrentE : currentStop<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hOrigin : origin<currentStop)
    (hLe : currentStop≤selected) (hSelectedRoom : selected<L)
    (hFrame : Frame e u E L currentStop 1)
    (hCases : u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8)
    (hEqual : currentStop=selected → u currentStop=8)
    (hPrefix : ∀ v, currentStop≤v → v<selected → MirroredThirdRow u L v=9)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14) :
    BaseOneStopProfile e u E L origin currentStop selected := by
  obtain ⟨hPrevious,hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hFrame
  have hNoSix : u currentStop≠6 := by
    by_cases hSame : currentStop=selected
    · have hEight : u currentStop=8 := hEqual hSame
      intro hSix
      exact (by decide : (8:Nat)≠6) (hEight.symm.trans hSix)
    · have hBefore : currentStop<selected := by omega
      have hNine : MirroredThirdRow u L currentStop=9 :=
        hPrefix currentStop (Nat.le_refl currentStop) hBefore
      exact physical_matched_one_no_six e u E L currentStop
        he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
        hUL hUB hTL hTB hRL hRB hPrevious hELow hNine
  have hStrictCases : currentStop<selected →
      u currentStop=4 ∨
        (u currentStop=8 ∧ currentStop+1=E ∧ selected=E ∧ u 1=8) := by
    intro hBefore
    rcases hCases with hFour | hSix | hEight
    · exact Or.inl hFour
    · exact False.elim (hNoSix hSix)
    · by_cases hRoom : currentStop+1<E
      · have hNine : MirroredThirdRow u L currentStop=9 :=
          hPrefix currentStop (Nat.le_refl currentStop) hBefore
        have hCover := successor_selected_cover (MirroredThirdRow u L)
          currentStop selected hBefore hPrefix hExit
        exact False.elim (physical_matched_one_no_eight e u E L currentStop
          he hu hEL heg heu hCurrent0 hRoom hU0 hT0 hR0
          ⟨hPrevious,hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ hNine hCover hEight)
      · exact Or.inr ⟨hEight,eight_successor_collision u E L currentStop selected
          hu hEL hCurrentE hBefore hSelectedRoom hRoom hEight⟩
  have hPosition :
      (currentStop<selected ∧
        (u currentStop=4 ∨
          (u currentStop=8 ∧ currentStop+1=E ∧ selected=E ∧ u 1=8))) ∨
      (currentStop=selected ∧ u currentStop=8 ∧
        (MirroredThirdRow u L selected=10 ∨
         MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)) := by
    by_cases hSame : currentStop=selected
    · exact Or.inr ⟨hSame,hEqual hSame,hExit⟩
    · have hBefore : currentStop<selected := by omega
      exact Or.inl ⟨hBefore,hStrictCases hBefore⟩
  have hInitialSeven : u 1=7 → currentStop<selected → u currentStop=4 := by
    intro hSecond hBefore
    rcases hStrictCases hBefore with hFour | hBoundary
    · exact hFour
    · have hEight : u 1=8 := hBoundary.2.2.2
      exact False.elim ((by decide : (7:Nat)≠8) (hSecond.symm.trans hEight))
  have hFourComplete : u currentStop=4 →
      BaseOneFourComplete e u E L currentStop selected := by
    intro hFour
    have hBefore := four_is_strict (u currentStop) currentStop selected hLe hEqual hFour
    exact selected_matched_one_four_following e u E L currentStop selected
      he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hPrevious hELow hFour hBefore
      hSelectedRoom hPrefix hExit
  have hCorridorComplete : selected<E → u currentStop=4 →
      BaseOneCorridorComplete e u E L currentStop selected := by
    intro hRoom hFour
    have hBefore := four_is_strict (u currentStop) currentStop selected hLe hEqual hFour
    exact selected_odd_seven_four_corridor e u E L currentStop selected
      he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hPrevious hELow hFour hBefore
      hRoom hPrefix hExit
  refine ⟨hNoSix,hPosition,hInitialSeven,hFourComplete,hCorridorComplete,?_⟩
  intro hRoom hFour hFirstSeven hSecondSeven hNextStrict hNextFour
  exact paired_return_from_complete e u E L origin currentStop selected hOrigin
    (hCorridorComplete hRoom hFour) hFirstSeven hSecondSeven hNextStrict hNextFour

end P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn
