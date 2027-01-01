import P196.Direct196Overflow.COneAOneG42MiddleKHistory
import P196.Direct196Overflow.EighthBoundaryLift

/-! SOURCE_ONLY_UNCOMPILED. Private SAME middle-K arithmetic.
The actual L/M/N attachment is still pending. -/
namespace Direct196Overflow.COneAOneG42MiddleKPorts
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem flat_fourteen_one_one
    (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : 1=(x+b)/10)
    (emitted : 14=(x+1)%10+(x+b)%10) :
    x=16 ∧ b=1 := by
  have lower : 9≤x := by omega
  by_cases edge : x=9
  · subst x
    omega
  · have interior : 10≤x := by omega
    omega

private theorem flat_zero_two_one_one
    (x b out : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : 1=(x+b)/10) (small : out=0 ∨ out=2)
    (emitted : out=(x+1)%10+(x+b)%10) :
    (x=9 ∧ out=0 ∧ b=1) ∨ (x=10 ∧ out=2 ∧ b=1) := by
  have lower : 9≤x := by omega
  by_cases edge : x=9
  · subst x
    omega
  · have interior : 10≤x := by omega
    omega

private theorem growing_sixteen
    (x h b : Nat) (bound : x≤18) (bitH : h≤1) (bitB : b≤1)
    (reverse : h=(x+b)/10)
    (emitted : 16=(x+1)%10+(18+h)%10) :
    (x=7 ∧ h=0) ∨ (x=16 ∧ h=1) := by
  by_cases zero : h=0
  · rw [zero] at reverse emitted
    omega
  · have one : h=1 := by omega
    rw [one] at reverse emitted
    omega

private theorem growing_middle_next
    (x z low b c out : Nat)
    (previous : x=7 ∨ x=16) (ordinary : low=x/10)
    (bound : z≤18) (bitB : b≤1) (bitC : c≤1)
    (reverse : b=(z+c)/10) (small : out=9 ∨ out=10)
    (emitted : out=(z+low)%10+(x+b)%10) :
    (z=2 ∧ out=9 ∧ b=0) ∨
    (z=3 ∧ out=10 ∧ b=0) ∨
    (z=11 ∧ out=9 ∧ b=1) ∨
    (z=12 ∧ out=10 ∧ b=1) := by
  rcases previous with seven | sixteen
  · have lowZero : low=0 := by rw [seven] at ordinary; omega
    rw [seven,lowZero,Nat.add_zero] at emitted
    by_cases zero : b=0
    · rw [zero] at reverse emitted
      omega
    · have one : b=1 := by omega
      rw [one] at reverse emitted
      omega
  · have lowOne : low=1 := by rw [sixteen] at ordinary; omega
    rw [sixteen,lowOne] at emitted
    by_cases zero : b=0
    · rw [zero] at reverse emitted
      omega
    · have one : b=1 := by omega
      rw [one] at reverse emitted
      omega

private theorem flat_seven_sixteen_zero_zero
    (x b out : Nat) (bit : b≤1)
    (reverse : 0=(x+b)/10) (choice : out=7 ∨ out=16)
    (emitted : out=x%10+(x+b)%10) :
    (x=3 ∧ b=1 ∧ out=7) ∨ (x=8 ∧ b=0 ∧ out=16) := by
  have upper : x≤9 := by omega
  omega

private theorem flat_selected_next
    (x b far out : Nat) (bound : x≤18) (bit : b≤1) (farBit : far≤1)
    (reverse : far=(x+b)/10)
    (choice : out=2 ∨ out=3 ∨ out=11 ∨ out=12)
    (emitted : out=x%10+(x+b)%10) :
    (out=2 ∧ x=1+10*far ∧ b=0) ∨
    (out=3 ∧ x=1+10*far ∧ b=1) ∨
    (out=11 ∧ x=5+10*far ∧ b=1) ∨
    (out=12 ∧ x=6+10*far ∧ b=0) := by
  by_cases zero : far=0
  · rw [zero] at reverse
    have upper : x≤9 := by omega
    omega
  · have one : far=1 := by omega
    rw [one] at reverse
    have lower : 9≤x := by omega
    by_cases edge : x=9
    · subst x
      omega
    · have interior : 10≤x := by omega
      omega

end Direct196Overflow.COneAOneG42MiddleKPorts
