import P196.Foundations.LychrelDigitSums
namespace P196.Research.Return40TenRows44Scalar
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem range_cases (u : Nat) (hu : 9≤u ∧ u≤11) :
    u=9 ∨ u=10 ∨ u=11 := by omega

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

theorem ten_rows_scalar (u t r q a b c : Nat)
    (hu : 9≤u ∧ u≤11) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eu : (u+a)/10=1) (et : (t+b)/10=0) (er : (r+c)/10=0)
    (ht : t=(u+1)%10+(u+a)%10)
    (hr : r=(t+1)%10+(t+b)%10)
    (hq : q=r%10+(r+c)%10)
    (support : q=0 ∨ q=1 ∨ q=2 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=14 ∨ q=15 ∨ q=16) :
    t≤3 ∧ r≤8 ∧
    ((u=9 ∧ t=0 ∧ r=1 ∧ q=2 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=9 ∧ t=0 ∧ r=2 ∧ q=5 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=10 ∧ t=1 ∧ r=3 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=10 ∧ t=1 ∧ r=3 ∧ q=7 ∧ a=0 ∧ b=0 ∧ c=1) ∨
    (u=10 ∧ t=1 ∧ r=4 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=10 ∧ t=2 ∧ r=5 ∧ q=11 ∧ a=1 ∧ b=0 ∧ c=1) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=14 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=11 ∧ t=3 ∧ r=7 ∧ q=15 ∧ a=0 ∧ b=0 ∧ c=1) ∨
    (u=11 ∧ t=3 ∧ r=8 ∧ q=16 ∧ a=0 ∧ b=1 ∧ c=0)) := by
  have uc := range_cases u hu
  have ac := bit_cases a ha
  have bc := bit_cases b hb
  have cc := bit_cases c hc
  rcases uc with rfl | rfl | rfl <;> rcases ac with rfl | rfl <;>
    rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at ht <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hr <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hq <;> subst q <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at eu et er support <;>
    first
    | exact (by decide)
    | omega

#print axioms ten_rows_scalar
end P196.Research.Return40TenRows44Scalar
