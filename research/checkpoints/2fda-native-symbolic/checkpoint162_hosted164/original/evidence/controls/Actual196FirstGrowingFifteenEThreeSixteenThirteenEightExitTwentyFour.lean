import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit
import P196.CapActualFirstHitNineRunTwentyFourContactObstruction

/-!
The SAME original k16/contact13/I17=8 post-run exits10/14 at19..24.
The previous full exit history gave19..25. If that SAME exit were25,
its existing F24=E24=9 and lower/reverse ports instantiate the exact
original-time right-buffer obstruction from the Cap contact module.

All old FirstHit, original selected records, physical maps, widths and
free suffix ports remain. The source-nine I18=4 alternative is retained.
The full generic transport and zero-output argument are reused exactly,
with no independent arithmetic credit. Neither remaining exit is excluded
at19..24, and the I17=7/9 arms remain open.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyFour

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit
open CapActualFirstHitNineRunTwentySixExitObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "postContactTwentyFour%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyFourContactObstruction
    (`CapActualFirstHitNineRunTwentyFourContactObstruction ++ n.getId)))

theorem original_sixteen_thirteen_eight_exit_twenty_four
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
    ∃ k, 19≤k ∧ k≤24 ∧ k+1<L ∧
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
  have old := original_sixteen_thirteen_eight_nine_exit
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk25,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run⟩ := old
  have hbound : k≤24 := by
    by_cases hsmall : k≤24
    · exact hsmall
    · have hk : k=25 := by omega
      have h24k : 24<k := by omega
      have at24 := run 24 (by decide) h24k
      have hF24 : columnSum f L 24=9 := at24.2.2.2.1
      have hE24 : columnSum e L 24=9 := at24.2.2.2.2.1
      have hFback : DecimalDigits.carry (columnSum f L) (L-25)=0 := by
        simpa only [hk] using hfr
      have hEback : DecimalDigits.carry (columnSum e L) (L-25)=0 := by
        simpa only [hk] using her
      have hforward25 : DecimalDigits.carry (columnSum f L) 25=1 := by
        simpa only [hk] using hfl
      have witnesses := kept.2
      obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
        _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
        _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,_tail⟩ := witnesses
      have base := ports.previous_remaining.previous.previous.1
      have hFcarry : DecimalDigits.carry (columnSum f L) 24=1 := by
        change SevenColumn.carry (columnSum f L 24)
          (DecimalDigits.carry (columnSum f L) 24)=1 at hforward25
        rw [hF24] at hforward25
        have hb := DecimalDigits.carry_bounded (columnSum f L) L
          base.admissible_F.2.2.1 24 (by omega)
        unfold SevenColumn.carry at hforward25
        omega
      have interval : ∀ m, 16≤m → m<24 → columnSum e L m=9 := by
        intro m hm hm24
        by_cases h16 : m=16
        · simpa only [h16] using he16
        by_cases h17 : m=17
        · simpa only [h17] using he17
        by_cases h18 : m=18
        · simpa only [h18] using he18
        exact (run m (by omega) (by omega)).2.2.2.2.1
      exact False.elim
        ((postContactTwentyFour% original_twenty_four_contact_impossible)
          tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
          segment0 frame time0 kept hi7 hi8 hi9 hi12 hi13 (by omega)
          interval hF24 hE24 hFcarry hFback hEback)
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hbound,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyFour

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyFour.original_sixteen_thirteen_eight_exit_twenty_four
