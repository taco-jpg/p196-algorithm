import P196.Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling
import P196.Actual196FirstGrowingOneSixteenTwelveEightActual

/-!
Exclude I9=12 in the SAME actual I8=8 survivor.
The accepted/pending exact original-S attachment supplies H8=18 and
G reverse9=0. The same canonical I has incoming I10>=9 and outgoing
I10<=8. The complete old record, all four actual predecessor words,
the original S and every unselected branch remain unchanged.
-/
namespace Actual196FirstGrowingOneSixteenTwelveEightTwelveActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingOneSixteenFourteenActual
open Actual196FirstGrowingOneSixteenElevenActual
open Actual196FirstGrowingOneSixteenTwelveActual
open Actual196FirstGrowingOneSixteenTwelveEightActual
open Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem first_growing_one_sixteen_twelve_eight_twelve_actual_impossible
    (t L N M V K W v : Nat) (e a p c s f g h i : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hi : Canonical (orbit 196 ((t-3)-1)) i L)
    (hpI : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (input : FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hv : v=1) (hi6 : columnSum i L 6=16)
    (hi7 : columnSum i L 7=12) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=12) : False := by
  subst v
  have hL10 := (oneSixteenZeroPrior% sixteen_seventh_width)
    (columnSum i L) L input.admissible_I input.width hpI hi6
  have hL11 : 11≤L := by
    by_cases hwide : 11≤L
    · exact hwide
    · have hLeq : L=10 := by omega
      have hi0 : columnSum i L 0=1 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) hpI
      have href := input.admissible_I.2.2.2.1 0 (by omega)
      have hindex : L-1-0=9 := by omega
      change columnSum i L 0=columnSum i L (L-1-0) at href
      rw [hindex] at href
      omega
  have hlower := actual_sixteen_twelve_eight_twelve_tenth_lower
    ((t-3)-1) L i input.width hi hpI hi6 hi7 hi8 hi9
  obtain ⟨_actual,_original,_input,hH8,_hG8,_hF8,_hE8,_hA8,_hP8,_hC8,
      _hIr9,_hHr9,hGr9,_hFr9,_hCr9,_hS5,_hS6,_hS7,_hS8⟩ :=
    first_growing_one_sixteen_twelve_eight_actual_successor
      t L N M V K W 1 e a p c s f g h i actual original hi hpI input
      rfl hi6 hi7 hi8
  have hupper := twelve_eight_twelve_same_outgoing_tenth_upper
    L N M V (columnSum i L) (columnSum h L) (columnSum g L)
      (columnSum f L) (columnSum e L) (columnSum a N)
      (columnSum p M) (columnSum c V)
      input hL11 hi8 hH8 hGr9 hi9
  omega

def FirstGrowingOneSixteenTwelveEightTwelveExcludedHistory
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat) : Prop :=
  FirstGrowingOneSixteenTwelveEightHistory t L N M V K W v e a p c s ∧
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
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=8 →
      columnSum h L 8=18 ∧ columnSum g L 8=16 ∧ columnSum f L 8=13 ∧
      columnSum e L 8=7 ∧ columnSum a N 8=11 ∧ columnSum p M 8=6 ∧
      columnSum c V 8=9 ∧
      DecimalDigits.carry (columnSum i L) (L-9)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-9)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-9)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-9)=1 ∧
      DecimalDigits.carry (columnSum c V) (V-9)=1 ∧
      columnSum s W 5=7 ∧ columnSum s W 6=4 ∧ columnSum s W 7=1 ∧
      columnSum s W 8≤1)
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=8 →
      columnSum i L 9≠12)

theorem refine_first_growing_one_sixteen_twelve_eight_twelve_excluded
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveEightHistory
      t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveEightTwelveExcludedHistory
      t L N M V K W v e a p c s := by
  obtain ⟨f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,htwelve,height⟩ :=
    old.2
  have prior := old.1.1
  have hnew : columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=8 →
      columnSum i L 9≠12 := by
    intro hi6 hi7 hi8 hi9
    exact first_growing_one_sixteen_twelve_eight_twelve_actual_impossible
      t L N M V K W v e a p c s f g h i prior.1.1.1 prior.1.2.1
      hHI.1 hHI.2.2.2.2.2 hrestriction.1 prior.1.2.2.1 hi6 hi7 hi8 hi9
  exact ⟨old,f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,
    htwelve,height,hnew⟩

end Actual196FirstGrowingOneSixteenTwelveEightTwelveActual

#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveActual.first_growing_one_sixteen_twelve_eight_twelve_actual_impossible
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveActual.refine_first_growing_one_sixteen_twelve_eight_twelve_excluded
