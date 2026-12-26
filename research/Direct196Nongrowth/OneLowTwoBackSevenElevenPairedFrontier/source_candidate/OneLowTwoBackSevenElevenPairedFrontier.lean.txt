import P196.Direct196Nongrowth.OneLowTwoBackSevenElevenBaseOneFrontier
import P196.Direct196Nongrowth.OneLowTwoBackBaseOnePairedFrontier

/- The entire original32 parent and all of its guards and witnesses remain.
   The existing first digit supplies only u0=1; u1=7 remains conclusion-side. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackSevenElevenPairedFrontier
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
open P196.Direct196Nongrowth.OneLowTwoBackSevenElevenFiniteCorridor
open P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn
open P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenCorridor
open P196.Direct196Nongrowth.OneLowTwoBackSevenElevenBaseOneStop
open P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopFrontier
open P196.Direct196Nongrowth.OneLowTwoBackSevenElevenBaseOneFrontier
open P196.Direct196Nongrowth.OneLowTwoBackBaseOnePairedFrontier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def SevenElevenPairedFrontierProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  SevenElevenBaseOneFrontierProgress e u E L start i selected ∧
  (∀ currentStop,
    i+10≤currentStop → currentStop≤selected → currentStop<E →
    Frame e u E L currentStop 1 →
    (u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8) →
    (currentStop=selected → u currentStop=8) →
    u 1=7 → u currentStop=4 →
    u (currentStop+1)=7 → u (currentStop+2)=7 →
    currentStop+3<selected → u (currentStop+3)=4 →
    BaseOnePairedPrefixReturn e u E L i currentStop selected)

private theorem later_stop_positive
    (i currentStop : Nat) (h : i+10≤currentStop) : 0<currentStop := by
  omega

private theorem original_before_later_stop
    (i currentStop : Nat) (h : i+10≤currentStop) : i<currentStop := by
  omega

private theorem prefix_start_before_later_stop
    (start i currentStop v : Nat)
    (hStart : start≤i) (hLater : i+10≤currentStop) (hCurrent : currentStop≤v) :
    start≤v := by
  omega

theorem selected_eight_three_seven_eleven_paired_frontier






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
    SevenElevenPairedFrontierProgress e u E L start i selected := by
  have hParent := selected_eight_three_seven_eleven_base_one_frontier
    e u E L start i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0
    hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro currentStop hLater hLe hCurrentE hFrame hCases hEqual
  have hCurrent0 : 0<currentStop := later_stop_positive i currentStop hLater
  have hOrigin : i<currentStop := original_before_later_stop i currentStop hLater
  have hCurrentPrefix : ∀ v, currentStop≤v → v<selected →
      MirroredThirdRow u L v=9 := by
    intro v hCurrent hBefore
    exact hPrefix v
      (prefix_start_before_later_stop start i currentStop v hStart hLater hCurrent) hBefore
  have hPaired := selected_base_one_paired_frontier e u E L i currentStop selected
    he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
    hOrigin hLe hSelectedL hFrame hCases hEqual hCurrentPrefix hExit
  exact hPaired.2 hFirst

end P196.Direct196Nongrowth.OneLowTwoBackSevenElevenPairedFrontier
