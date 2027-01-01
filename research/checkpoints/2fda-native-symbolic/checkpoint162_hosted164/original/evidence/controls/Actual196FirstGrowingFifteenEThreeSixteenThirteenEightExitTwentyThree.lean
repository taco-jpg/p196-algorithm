import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyFour
import P196.CapActualFirstHitNineRunTwentyFourExitObstruction

/-!
Remove the SAME original post-run exit24, retaining every old witness and port.
The existing F23=9, lower-F24=1 and reverse-F24=0 supply E24 positive through
the exact prior contact helper. The exact original-time positive-exit callback
then excludes this last position. No new transport or scalar classification is
credited here. The remaining post-run exits19..23 and all other arms stay open.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyThree

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit
open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyFour

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "postExitContact%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyFourContactObstruction
    (`CapActualFirstHitNineRunTwentyFourContactObstruction ++ n.getId)))

macro "postExitTwentyFour%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyFourExitObstruction
    (`CapActualFirstHitNineRunTwentyFourExitObstruction ++ n.getId)))

theorem original_sixteen_thirteen_eight_exit_twenty_three
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=8) :
    OriginalNineRunTwentySixExcludedHistory W t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum e L 16=9 ∧ columnSum e L 17=9 ∧ columnSum e L 18=9 ∧
    ∃ k, 19≤k ∧ k≤23 ∧ k+1<L ∧
      (columnSum i L k=10 ∨ columnSum i L k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧
      DecimalDigits.carry (columnSum h L) k=1 ∧
      DecimalDigits.carry (columnSum g L) k=1 ∧
      DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 19≤m → m<k →
        columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
        columnSum f L m=9 ∧ columnSum e L m=9 ∧
        DecimalDigits.carry (columnSum e L) (L-m)=0) := by
  have old := original_sixteen_thirteen_eight_exit_twenty_four
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk24,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run⟩ := old
  have hk23 : k≤23 := by
    by_cases hk : k=24
    · subst k
      have witnesses := kept.2
      obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
        _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
        _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,_tail⟩ := witnesses
      have base := ports.previous_remaining.previous.previous.1
      have hF23 : columnSum f L 23=9 := (run 23 (by decide) (by decide)).2.2.2.1
      have hforward23 : DecimalDigits.carry (columnSum f L) 23=1 := by
        have hb := DecimalDigits.carry_bounded (columnSum f L) L
          base.admissible_F.2.2.1 23 (by omega)
        have hnext := hfl
        change (columnSum f L 23+DecimalDigits.carry (columnSum f L) 23)/10=1 at hnext
        rw [hF23] at hnext
        omega
      have hpositive : 1≤columnSum e L 24 :=
        (postExitContact% following_contact_positive)
          (columnSum f L) (columnSum e L) L 23
          base.admissible_F base.mode_F base.map_FE (by omega)
          hF23 hforward23 hfr
      have interval : ∀ m, 16≤m → m<24 → columnSum e L m=9 := by
        intro m hm hm24
        by_cases h16 : m=16
        · simpa only [h16] using he16
        by_cases h17 : m=17
        · simpa only [h17] using he17
        by_cases h18 : m=18
        · simpa only [h18] using he18
        exact (run m (by omega) hm24).2.2.2.2.1
      exact False.elim
        ((postExitTwentyFour% original_twenty_four_positive_exit_impossible)
          tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
          segment0 frame time0 kept hi7 hi8 hi9 hi12 hi13 hkL
          interval hpositive her)
    · omega
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk23,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyThree

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyThree.original_sixteen_thirteen_eight_exit_twenty_three
