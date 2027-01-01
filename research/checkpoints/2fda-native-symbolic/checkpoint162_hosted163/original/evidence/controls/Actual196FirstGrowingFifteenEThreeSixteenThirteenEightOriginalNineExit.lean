import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit
import P196.CapActualFirstHitNineRunTwentySixExitObstruction

/-!
The SAME original FirstHit and complete selected actual history bound the
post-contact13/I17=8 common-nine exit. The finite-run source retains the real
I18=4 alternative and all five physical maps; the exact Cap conditional
E-run bound supplies the only original-time contradiction here.

The existing selected callback excludes an even marker26 while E remains9
with reverse carry0. Therefore the next finite I-exit10/14 occurs by25.
This retains positions19..25, all free suffix ports, and the other k16 arms.
No earlier Low is promoted to GrowingLow and no FirstHit segment is shifted.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit
open CapActualFirstHitNineRunTwentySixExitObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem post_run_bound
    (E : Nat → Nat) (L k : Nat)
    (selected : ∀ n, 16≤n → n+1<L →
      DecimalDigits.carry E (L-n)=0 →
      (∀ m, 16≤m → m<n → E m=9) → n%2=0 → n≤24)
    (hkL : k+1<L) (he16 : E 16=9) (he17 : E 17=9) (he18 : E 18=9)
    (hport : DecimalDigits.carry E (L-k)=0)
    (run : ∀ m, 19≤m → m<k → E m=9 ∧ DecimalDigits.carry E (L-m)=0) :
    k≤25 := by
  by_cases hk : k≤25
  · exact hk
  · have h26k : 26≤k := by omega
    have hreverse : DecimalDigits.carry E (L-26)=0 := by
      by_cases hk26 : k=26
      · simpa only [hk26] using hport
      · exact (run 26 (by decide) (by omega)).2
    have interval : ∀ m, 16≤m → m<26 → E m=9 := by
      intro m hm hm26
      by_cases h16 : m=16
      · simpa only [h16] using he16
      by_cases h17 : m=17
      · simpa only [h17] using he17
      by_cases h18 : m=18
      · simpa only [h18] using he18
      exact (run m (by omega) (by omega)).1
    have impossible := selected 26 (by decide) (by omega) hreverse interval (by decide)
    omega

theorem original_sixteen_thirteen_eight_nine_exit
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
    ∃ k, 19≤k ∧ k≤25 ∧ k+1<L ∧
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
  have bounded := original_nine_run_exit_below_twenty_six
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13
  obtain ⟨kept,he16,he17,he18,k,hk19,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run⟩ :=
    actual_sixteen_thirteen_eight_nine_exit
      t tI L N M V K0 W0 v i h g f e a p c s history
      hi7 hi8 hi9 hi12 hi13 hi16 hi17
  have hk25 := post_run_bound (columnSum e L) L k bounded.2 hkL he16 he17 he18 her
    (fun m hm hmk => ⟨(run m hm hmk).2.2.2.2.1,(run m hm hmk).2.2.2.2.2⟩)
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk25,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit.original_sixteen_thirteen_eight_nine_exit
