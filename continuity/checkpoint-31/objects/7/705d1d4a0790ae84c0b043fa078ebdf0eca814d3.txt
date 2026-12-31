import P196.Actual196C2BOneGrowingTerminalIncoming
import P196.Actual196C2BOneJZeroPositiveActualBoundary

/-!
Compatibility with the exact historical terminal record.
The historical supplier's later native history is unresolved in this packet;
this source is not proposed for execution before that custody is established.
The original record is retained as a conjunct. Only its growing incoming arm
is excluded when the selected actual positive frame belongs to the SAME time.
The old nongrowing arm and every existing witness are retained.
-/
namespace Actual196C2BOneJZeroPositiveOriginalCompatibility

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneSixthCoupling
open Actual196C2BOneGrowingTerminalIncoming
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveActualBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem terminal_record_projection
    (t K j u : Nat) (r : Nat → Nat)
    (history : BOneGrowingTerminalHistory t K j u r) :
    OriginalGrowingSixthHistory t K j u r := by
  obtain ⟨hd,hK7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hK11,v,hv,hr5,hl6,hVeq,ha6,hal6,_incoming⟩ := history
  exact ⟨hd,hK7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har,hK11,v,hv,hr5,hl6,hVeq,ha6,hal6⟩

theorem positive_original_terminal_nongrowing
    (t L N M V W v cbit n : Nat)
    (e a p c s I H G F : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (positive : FirstGrowingPositivePortFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hs : Canonical (orbit 196 (t+7)) s W)
    (sixths : BOneSixthCases 0 cbit n (columnSum s W 5))
    (old : BOneFifthGrowingTerminalHistory (t+7) W 0 cbit n s) :
    BOneFifthGrowingTerminalHistory (t+7) W 0 cbit n s ∧
    ∃ r K, Canonical (orbit 196 (t+7-1)) r K ∧
      6≤K ∧ t+7-1<t+7 ∧ nextWidth (columnSum r K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum r K) K i=columnSum s W i) ∧
      DecimalDigits.carry (columnSum r K) K=0 ∧ K=W ∧
      wordPrefix (columnSum r K) 4=[5,2,7,3+5*cbit] ∧
      BOneNongrowingFifthFrame 0 cbit n K (columnSum r K) := by
  refine ⟨old,?_⟩
  obtain ⟨r,K,hr,hK,ht,hw,hcols,hmodes⟩ := old
  refine ⟨r,K,hr,hK,ht,hw,hcols,?_⟩
  rcases hmodes with hng | ⟨hc1,hg,hKW,_hp,hframe⟩
  · exact hng
  · exfalso
    obtain ⟨hn1,u,_z,_hu,_hz,_hq4,_hl5,_hr4,_hr5,_htail,hterminal⟩ := hframe
    have htime : t+7-1=t+6 := by omega
    have hprevious : OriginalGrowingSixthHistory (t+6) K 0 u r := by
      simpa only [htime] using
        terminal_record_projection (t+7-1) K 0 u r hterminal
    have hsbound : columnSum s W 5=7 ∨ columnSum s W 5=8 := by
      have hupper := sixths.2 hc1
      rw [hn1] at hupper
      unfold BOneUpperSixthCases at hupper
      omega
    have history : OriginalActualSuccessorHistory t K W s := {
      s_actual := hs
      earlier := ⟨r,u,hprevious,hKW,hw,hcols,hg⟩
      terminal_sixth := hsbound
    }
    exact first_growing_positive_actual_successor_impossible
      t L N M V K W v e a p c s I H G F actual positive history

#print axioms positive_original_terminal_nongrowing

end Actual196C2BOneJZeroPositiveOriginalCompatibility
