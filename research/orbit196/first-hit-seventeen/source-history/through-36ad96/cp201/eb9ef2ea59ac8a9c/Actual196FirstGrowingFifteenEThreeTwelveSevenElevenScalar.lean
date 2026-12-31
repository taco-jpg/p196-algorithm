import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightScalar

/-!
Small analytic balances for the selected eleventh position. Reverse ports
remain independent until their own carry equations determine them.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar
open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem carry_one_lower
    (x r : Nat) (hr : r<2) (hc : carry x r=1) : 9≤x := by
  change (x+r)/10=1 at hc
  omega

theorem twelve_seven_eleven_incoming
    (i j ir jr : Nat)
    (hj : j≤13) (hir : ir<2) (hjr : jr<2)
    (hIr : carry i ir=1)
    (hem : i=lowDigit j 1+lowDigit 10 (carry j jr)) :
    i=9 ∧ j=8 ∧ ir=1 ∧ carry j jr=0 := by
  have hi := carry_one_lower i ir hir hIr
  by_cases hj8 : j≤8
  · have hc := (eThreeEightAccepted% small_column_carry) j jr hj8 hjr
    have hd := (eThreeEightAccepted% small_column_digit) j 1 (by omega)
    rw [hc,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    have hjEq : j=8 := by omega
    have hiEq : i=9 := by omega
    have hcarry := (eThreeEightAccepted% nine_column_carry) ir hir
    have hirEq : ir=1 := by
      rw [hiEq,hcarry] at hIr
      exact hIr
    exact ⟨hiEq,hjEq,hirEq,hc⟩
  · by_cases hj9 : j=9
    · have hc := (eThreeEightAccepted% nine_column_carry) jr hjr
      have hd := (eThreeEightAccepted% high_column_digit) 10 jr
        (by decide) (by decide) hjr
      rw [hj9,hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega
    · have hj10 : 10≤j := by omega
      have hc := (eThreeEightAccepted% high_column_carry) j jr hj10
        (by omega) hjr
      have hd := (eThreeEightAccepted% high_column_digit) j 1 hj10
        (by omega) (by decide)
      rw [hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega

theorem twelve_seven_eleven_terminal
    (a p c ar pr : Nat) (har : ar<2) (hpr : pr<2)
    (hEA : a=lowDigit 9 0+lowDigit 9 0)
    (hAP : p=lowDigit a 1+lowDigit 18 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 10 (carry p pr)) :
    a=18 ∧ p=18 ∧ c=10 ∧ carry a ar=1 ∧ carry p pr=1 := by
  have ha : a=18 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA
  have haCarry : carry a ar=1 := by
    rw [ha]
    exact (eThreeEightAccepted% high_column_carry) 18 ar
      (by decide) (by decide) har
  rw [haCarry,ha] at hAP
  have hp : p=18 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP
  have hpCarry : carry p pr=1 := by
    rw [hp]
    exact (eThreeEightAccepted% high_column_carry) 18 pr
      (by decide) (by decide) hpr
  rw [hpCarry,hp] at hPC
  have hc : c=10 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC
  exact ⟨ha,hp,hc,haCarry,hpCarry⟩

#print axioms twelve_seven_eleven_incoming
#print axioms twelve_seven_eleven_terminal

end Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar
