import P196.Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthCoupling
import P196.Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual

/-!
The actual I8=3,I9=11 family cannot have F reverse-nine zero:
its same incoming history gives I10>=2, while that port gives I10<=1.
The surviving port is one; the same F8,E8 columns are13,7.
The complete old record, original S, four old witnesses, full maps,
all44 frame fields and every unselected alternative are retained.
No entire I9=11 exclusion, earlier FirstHit, or descent is claimed.
-/
namespace Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingSixteenFourteenIncoming
open Actual196FirstGrowingOneSixteenTwelveThreeNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem first_growing_one_sixteen_twelve_three_eleven_actual_ports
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
    (hi9 : columnSum i L 9=11) :
    FirstGrowingActualFrame t L N M V v e a p c ∧
    OriginalFifthActualSuccessorHistory t K W s ∧
    FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    DecimalDigits.carry (columnSum g L) (L-9)=0 ∧
    DecimalDigits.carry (columnSum f L) (L-9)=1 ∧
    columnSum f L 8=13 ∧ columnSum e L 8=7 ∧
    2≤columnSum i L 10 := by
  subst v
  obtain ⟨_actual,_original,_input,hH8,_hHr9,hG8,hF8,hE8,_hIr9,_hI9lo,_hI9hi⟩ :=
    first_growing_one_sixteen_twelve_three_actual_ninth
      t L N M V K W 1 e a p c s f g h i
      actual original hi hpI input rfl hi6 hi7 hi8
  have hL10 := (oneSixteenZeroPrior% sixteen_seventh_width)
    (columnSum i L) L input.admissible_I input.width hpI hi6
  have hL11 : 11≤L := by
    by_cases hwide : 11≤L
    · exact hwide
    · have hLeq : L=10 := by omega
      have hi0 : columnSum i L 0=1 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) hpI
      have href := input.admissible_I.2.2.2.1 0 (by omega)
      rw [hLeq] at href
      change columnSum i L 0=columnSum i L 9 at href
      omega
  have hI10 := actual_sixteen_twelve_three_eleven_tenth_lower
    ((t-3)-1) L i input.width hi hpI hi6 hi7 hi8 hi9
  obtain ⟨hGr9,hconditional⟩ := twelve_three_eleven_same_outgoing_tenth_bound
    L N M V (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      input hL11 hi8 hi9 hH8 hG8
  have hFr9bit := DecimalDigits.carry_bounded (columnSum f L) L
    input.admissible_F.2.2.1 (L-9) (Nat.sub_le L 9)
  have hFr9 : DecimalDigits.carry (columnSum f L) (L-9)=1 := by
    by_cases hz : DecimalDigits.carry (columnSum f L) (L-9)=0
    · have hupper := hconditional hz
      omega
    · omega
  have hF8fixed : columnSum f L 8=13 := by
    simpa only [hGr9,Nat.add_zero] using hF8
  have hE8fixed : columnSum e L 8=7 := by
    simpa only [hGr9,hFr9,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd] using hE8
  exact ⟨actual,original,input,hGr9,hFr9,hF8fixed,hE8fixed,hI10⟩

def FirstGrowingOneSixteenTwelveThreeElevenNinthHistory
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat) : Prop :=
  FirstGrowingOneSixteenTwelveThreeFourteenExcludedHistory t L N M V K W v e a p c s ∧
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

theorem refine_first_growing_one_sixteen_twelve_three_eleven_ninth
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveThreeFourteenExcludedHistory
      t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveThreeElevenNinthHistory
      t L N M V K W v e a p c s := by
  obtain ⟨f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,htwelve,
    hninth,hfourteenNinth⟩ := old.2
  have prior := old.1.1.1
  have hnew : columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=3 →
      columnSum i L 9=11 →
      DecimalDigits.carry (columnSum g L) (L-9)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-9)=1 ∧
      columnSum f L 8=13 ∧ columnSum e L 8=7 ∧
      2≤columnSum i L 10 := by
    intro hi6 hi7 hi8 hi9
    have hports := first_growing_one_sixteen_twelve_three_eleven_actual_ports
      t L N M V K W v e a p c s f g h i prior.1.1.1 prior.1.2.1
      hHI.1 hHI.2.2.2.2.2 hrestriction.1 prior.1.2.2.1 hi6 hi7 hi8 hi9
    exact hports.2.2.2
  exact ⟨old,f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,htwelve,
    hninth,hfourteenNinth,hnew⟩

end Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.first_growing_one_sixteen_twelve_three_eleven_actual_ports
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthActual.refine_first_growing_one_sixteen_twelve_three_eleven_ninth
