import P196.Actual196FirstGrowingOneSixteenTwelveThreeHighNinthCoupling
import P196.Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual

/-!
The complete actual I8=3 history has I10 between2 and I9, with width at least12.
The two I/H reverse-ten bits cannot both be1; if both are0, G reverse-ten is1.
The earlier Eleven record and the same original S and four witnesses are retained.
Every surviving I9 arm and the unselected I8=8 arm remain open.
-/
namespace Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingSixteenFourteenIncoming
open Actual196FirstGrowingOneSixteenTwelveThreeNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeHighNinthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem first_growing_one_sixteen_twelve_three_actual_tenth_guards
    (t L N M V K W v : Nat) (e a p c s f g h i : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hi : Canonical (orbit 196 ((t-3)-1)) i L)
    (hpI : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (input : FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hv : v=1) (hi6 : columnSum i L 6=16)
    (hi7 : columnSum i L 7=12) (hi8 : columnSum i L 8=3)
    (hi9upper : columnSum i L 9≤13) :
    FirstGrowingActualFrame t L N M V v e a p c ∧
    OriginalFifthActualSuccessorHistory t K W s ∧
    FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    12≤L ∧ 2≤columnSum i L 10 ∧ columnSum i L 10≤columnSum i L 9 ∧
    (DecimalDigits.carry (columnSum i L) (L-10)=0 ∨
      DecimalDigits.carry (columnSum h L) (L-10)=0) ∧
    (DecimalDigits.carry (columnSum i L) (L-10)=0 →
      DecimalDigits.carry (columnSum h L) (L-10)=0 →
      DecimalDigits.carry (columnSum g L) (L-10)=1) := by
  subst v
  obtain ⟨_actual,_original,_input,hH8,_hHr9,_hG8,_hF8,_hE8,_hIr9,hI9lo,_hI9hi⟩ :=
    first_growing_one_sixteen_twelve_three_actual_ninth
      t L N M V K W 1 e a p c s f g h i
      actual original hi hpI input rfl hi6 hi7 hi8
  obtain ⟨hL12,hgap,hupper⟩ := actual_sixteen_twelve_three_tenth_bounds
    ((t-3)-1) L i input.width hi hpI hi6 hi7 hi8 (by omega)
  have hlower : 2≤columnSum i L 10 := by
    by_cases h11 : columnSum i L 9=11
    · obtain ⟨_a,_o,_w,_gr,_fr,_f8,_e8,hbound⟩ :=
        first_growing_one_sixteen_twelve_three_eleven_actual_ports
          t L N M V K W 1 e a p c s f g h i
          actual original hi hpI input rfl hi6 hi7 hi8 h11
      exact hbound
    · omega
  obtain ⟨hpair,htriple⟩ := twelve_three_same_outgoing_tenth_reverse_guards
    L N M V (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      input (by omega) hi8 hI9lo hi9upper hH8 hlower hupper
  exact ⟨actual,original,input,hL12,hlower,hupper,hpair,htriple⟩

def FirstGrowingOneSixteenTwelveThreeHighNinthHistory
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat) : Prop :=
  FirstGrowingOneSixteenTwelveThreeElevenNinthHistory t L N M V K W v e a p c s ∧
  ∃ f g h i,
    SameNongrowingSixStep t L e f
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v] ∧
    SameNongrowingSixStep (t-1) L f g
      [9,6,12,11,14,7+v] [4,13,5,15,16,13] ∧
    SameNongrowingSixStep (t-2) L g h
      [4,13,5,15,16,13] [2,6,12,17,7,16] ∧
    SameNongrowingSixStep (t-3) L h i
      [2,6,12,17,7,16] [1,3,6,8,13,17] ∧
    FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    (columnSum i L 6=16 → columnSum i L 7≠14) ∧
    (columnSum i L 6=16 → columnSum i L 7≠11) ∧
    (columnSum i L 6=16 → columnSum i L 7=12 →
      DecimalDigits.carry (columnSum i L) (L-8)=0 ∧
      ((columnSum i L 8=3 ∧ DecimalDigits.carry (columnSum h L) (L-8)=0 ∧
          columnSum f L 7=4 ∧ columnSum e L 7=9) ∨
       (columnSum i L 8=8 ∧ DecimalDigits.carry (columnSum h L) (L-8)=1 ∧
          columnSum f L 7=6 ∧ columnSum e L 7=13)))
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=3 →
      columnSum h L 8=8 ∧ DecimalDigits.carry (columnSum h L) (L-9)=0 ∧
      columnSum g L 8=16 ∧ columnSum f L 8=13+DecimalDigits.carry (columnSum g L) (L-9) ∧
      columnSum e L 8=6+2*DecimalDigits.carry (columnSum g L) (L-9)+
        DecimalDigits.carry (columnSum f L) (L-9) ∧
      DecimalDigits.carry (columnSum i L) (L-9)=1 ∧
      11≤columnSum i L 9 ∧ columnSum i L 9≤14)
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=3 →
      columnSum i L 9≤13)
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=3 →
      columnSum i L 9=11 →
      DecimalDigits.carry (columnSum g L) (L-9)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-9)=1 ∧
      columnSum f L 8=13 ∧ columnSum e L 8=7 ∧
      2≤columnSum i L 10)
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=3 →
      12≤L ∧ 2≤columnSum i L 10 ∧ columnSum i L 10≤columnSum i L 9 ∧
      (DecimalDigits.carry (columnSum i L) (L-10)=0 ∨
        DecimalDigits.carry (columnSum h L) (L-10)=0) ∧
      (DecimalDigits.carry (columnSum i L) (L-10)=0 →
        DecimalDigits.carry (columnSum h L) (L-10)=0 →
        DecimalDigits.carry (columnSum g L) (L-10)=1))

theorem refine_first_growing_one_sixteen_twelve_three_high_ninth
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveThreeElevenNinthHistory
      t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveThreeHighNinthHistory
      t L N M V K W v e a p c s := by
  obtain ⟨f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,htwelve,
    hninth,hfourteenNinth,helevenNinth⟩ := old.2
  have prior := old.1.1.1.1
  have hnew : columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=3 →
      12≤L ∧ 2≤columnSum i L 10 ∧ columnSum i L 10≤columnSum i L 9 ∧
      (DecimalDigits.carry (columnSum i L) (L-10)=0 ∨
        DecimalDigits.carry (columnSum h L) (L-10)=0) ∧
      (DecimalDigits.carry (columnSum i L) (L-10)=0 →
        DecimalDigits.carry (columnSum h L) (L-10)=0 →
        DecimalDigits.carry (columnSum g L) (L-10)=1) := by
    intro hi6 hi7 hi8
    have hports := first_growing_one_sixteen_twelve_three_actual_tenth_guards
      t L N M V K W v e a p c s f g h i prior.1.1.1 prior.1.2.1
      hHI.1 hHI.2.2.2.2.2 hrestriction.1 prior.1.2.2.1 hi6 hi7 hi8
      (hfourteenNinth hi6 hi7 hi8)
    exact hports.2.2.2
  exact ⟨old,f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,htwelve,
    hninth,hfourteenNinth,helevenNinth,hnew⟩

end Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.first_growing_one_sixteen_twelve_three_actual_tenth_guards
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthActual.refine_first_growing_one_sixteen_twelve_three_high_ninth
