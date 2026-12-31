import P196.Actual196NineThirteenNineGrowingHighReturnAttachment
import P196.Actual196C2BOneJZeroFirstGrowingEighthActual

/-! Composition only: attach the accepted actual eighth history to the SAME
E, A, P and C selected by the complete high-return predecessor history.
The whole old tuple remains. No outer alternative is excluded. -/
namespace Actual196C2BOneGrowingHighReturnActualFrame

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196NineThirteenNineGrowingHighReturnHistory
open Actual196NineThirteenNineGrowingHighReturnAttachment

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstPHighReturnActualHistory
    (t L V v : Nat) (p c : Nat → Nat) : Prop :=
  FirstPHighSixthGrowingHighReturnHistory t L v p ∧
  ∃ e a K N, 2≤t ∧
    FirstGrowingActualFrame (t-2) K N L V v e a p c ∧
    FirstGrowingActualEighthHistory (t-2) K N L V v e a p c

theorem refine_first_p_high_return_actual_history
    (t L V v : Nat) (p c : Nat → Nat)
    (old : FirstPHighSixthGrowingHighReturnHistory t L v p)
    (hpActual : Canonical (orbit 196 t) p L)
    (hcActual : Canonical (orbit 196 (t+1)) c V)
    (hLV : L+1=V)
    (hpNext : nextWidth (columnSum p L) L=V)
    (hpMode : DecimalDigits.carry (columnSum p L) L=1)
    (hpCols : ∀ j, j<V → nextColumns (columnSum p L) L j=columnSum c V j)
    (hpPrefix : wordPrefix (columnSum p L) 6=[10,3,4,0,5,11+v])
    (hcPrefix : wordPrefix (columnSum c V) 6=[1,4,7,4,5,7+v])
    (hcBack : DecimalDigits.carry (columnSum c V) (V-6)=1) :
    FirstPHighReturnActualHistory t L V v p c := by
  have retained := old
  obtain ⟨a,N,ha,_hN,haAge,hNL,haNext,haCols,haMode,_haFrame,
    s,_m,_hs,_hm,haPrefix,_hl1,_hl2,_hl3,_hl4,_hl5,_hl6,
    _hr1,_hr2,_hr3,_hr4,_hr5,_hr6,_hlast,_hIncoming,_hHigh,_hEarlier,
    hs0,_hGrowing,_hSecond,hReturn⟩ := old
  obtain ⟨e,K,_he,_hK,heAge,heNext,heCols,_heCases,_heOne,_heData,_heZero,
    _heS0,hKN,heMode,_heFrame,_heSecond,heForced⟩ := hReturn
  have ht2 : 2≤t := by omega
  have hEtime : (t-1)-1=t-2 := by omega
  have hAtime : (t-2)+1=t-1 := by omega
  have hPtime : (t-2)+2=t := by omega
  have hCtime : (t-2)+3=t+1 := by omega
  have previous : EighteenThirteenFiveGrowingEarlierHistory (t-2) K v e := by
    simpa only [hEtime] using heForced.earlier
  have hAPrefix : wordPrefix (columnSum a N) 6=[9,13,9,9,14,6+v] := by
    simpa only [hs0,Nat.mul_zero,Nat.add_zero] using haPrefix
  have frame : FirstGrowingActualFrame (t-2) K N L V v e a p c := {
    previous := previous
    a_actual := by simpa only [hAtime] using ha
    p_actual := by simpa only [hPtime] using hpActual
    c_actual := by simpa only [hCtime] using hcActual
    width_EA := hKN
    width_AP := hNL
    width_PC := hLV
    next_EA := heNext
    next_AP := haNext
    next_PC := hpNext
    mode_E := heMode
    mode_A := haMode
    mode_P := hpMode
    map_EA := heCols
    map_AP := haCols
    map_PC := hpCols
    prefix_A := hAPrefix
    prefix_P := hpPrefix
    prefix_C := hcPrefix
    back_C_six := hcBack }
  exact ⟨retained,e,a,K,N,ht2,frame,
    refine_first_growing_actual_eighth_history (t-2) K N L V v e a p c frame⟩

theorem first_p_high_return_actual_preserves
    (t L V v : Nat) (p c : Nat → Nat)
    (h : FirstPHighReturnActualHistory t L V v p c) :
    FirstPHighSixthGrowingHighReturnHistory t L v p := h.1

#print axioms refine_first_p_high_return_actual_history
#print axioms first_p_high_return_actual_preserves

end Actual196C2BOneGrowingHighReturnActualFrame
