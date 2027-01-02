import Lean
import P196.Actual196OriginalTwelveSevenThirteenFirstFour
import P196.Actual196OriginalDoubleZeroBroadMiddleEight
import P196.Actual196OriginalHighTailObstruction

/-! Original-time obstruction for C24=13 and C25>=10.
The whole prior BroadJoin proof is reused with the same original successor
frame, exact times and the new tightly bounded first-four transport. -/
namespace Actual196OriginalTwelveSevenThirteenObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem original_twelve_seven_thirteen_impossible
    (tau W F t V W0 : Nat) (gFinal final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (time0 : t+21=tau) (h29V : 29<V)
    (hC10 : columnSum c V 10=0) (hC11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j≤21 → columnSum c V j=18)
    (hC22 : columnSum c V 22=12) (hC23 : columnSum c V 23=7)
    (hC24 : columnSum c V 24=13) (hC25 : 10≤columnSum c V 25) : False := by
  have hs := same.1
  obtain ⟨terminal,b,d,r,_hterminal,_hb,_hd,_hr,hcolumns,successors⟩ := same.2
  have hVW := successors.width_RS
  have h30W0 : 30<W0 := by omega
  obtain ⟨hS0,hS1,hS2,hS3,hS4,hS12,hS13,hSblock,hS21,hS22,hS23,hS24⟩ :=
    Actual196OriginalTwelveSevenThirteenFirstFour.same_successor_twelve_seven_thirteen_first_four
      V W0 (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W0) successors h29V
      (by rw [hcolumns 10 (by omega)]; exact hC10)
      (by rw [hcolumns 11 (by omega)]; exact hC11)
      (by intro j hj hk; rw [hcolumns j (by omega)]; exact hblock j hj (by omega))
      (by rw [hcolumns 22 (by omega)]; exact hC22)
      (by rw [hcolumns 23 (by omega)]; exact hC23)
      (by rw [hcolumns 24 (by omega)]; exact hC24)
      (by rw [hcolumns 25 (by omega)]; exact hC25)
  obtain ⟨X,hXiter,hxa,hX0,_hX15,hX16,hXblock,hX20,hX21⟩ :=
    Actual196OriginalDoubleZeroBroadMiddleEight.double_zero_broad_middle_eight
      (columnSum s W0) W0 successors.admissible_S h30W0
      hS0 hS1 hS2 hS3 hS4 hS12 hS13 hSblock hS21 hS22 hS23
      (by constructor <;> omega)
  have hcan : Canonical (value s W0) s W0 :=
    ⟨hs.1,hs.2.1,hs.2.2.1,rfl⟩
  obtain ⟨x,hx,hrep⟩ :=
    iterPairs_representation (value s W0) s (columnSum s W0) W0 8 hcan
      (fun _ _ => rfl)
  rw [hXiter] at hx hrep
  have htimeX : (t+7)+8=t+15 := by omega
  rw [hs.2.2.2,← LychrelCertificates.orbit_add,htimeX] at hx
  exact Actual196OriginalHighTailObstruction.original_five_step_high_tail_impossible
    tau W F (t+15) (W0+2) gFinal final x segment0 hx (by omega) (by omega)
    (by rw [hrep 0 (by omega)]; exact hX0)
    (by rw [hrep 16 (by omega)]; exact hX16)
    (by rw [hrep 17 (by omega)]; exact hXblock 17 (by decide) (by decide))
    (by rw [hrep 18 (by omega)]; exact hXblock 18 (by decide) (by decide))
    (by rw [hrep 19 (by omega)]; exact hXblock 19 (by decide) (by decide))
    (by rw [hrep 20 (by omega)]; exact hX20)
    (by rw [hrep 21 (by omega)]; exact hX21)

#print axioms Actual196OriginalTwelveSevenThirteenObstruction.original_twelve_seven_thirteen_impossible

end Actual196OriginalTwelveSevenThirteenObstruction
