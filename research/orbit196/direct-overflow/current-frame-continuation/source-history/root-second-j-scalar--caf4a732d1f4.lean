import Lean

/-! SOURCE_ONLY_UNCOMPILED. Necessary scalar consequences for the
complementary J6=15 branch. Actual-history attachment remains in progress. -/
namespace Direct196Overflow.COneAOneG47SecondJScalarDraft
set_option autoImplicit false

theorem first_reflected (b : Nat) (bit : b≤1)
    (emitted : 15=7+(7+b)%10) : b=1 := by omega

theorem first_ten (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 1=x%10+(x+b)%10) : x=10 ∧ b=1 := by omega

theorem first_fourteen (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 9=(x+1)%10+(x+b)%10) : x=14 ∧ b=0 := by omega

theorem second_four_or_fourteen (x b : Nat) (bound : x≤18) (bit : b≤1)
    (emitted : 10=(x+1)%10+(x+b)%10) :
    (x=4 ∨ x=14) ∧ b=1 := by omega

theorem second_sixteen (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 14=(x+1)%10+(x+b)%10) : x=16 ∧ b=1 := by omega

theorem second_seventeen (x b : Nat) (bound : x≤18) (bit : b≤1)
    (reverse : (x+b)/10=1)
    (emitted : 14=x%10+(x+b)%10) : x=17 ∧ b=0 := by omega

theorem growing_fourteen (v x b : Nat) (source : v=6 ∨ v=15)
    (bound : x≤18) (bit : b≤1)
    (emitted : 14=(x+v/10)%10+(v+(x+b)/10)%10) :
    x=8 ∨ x=17 := by
  rcases source with rfl | rfl <;> omega

theorem growing_sixteen (v x b : Nat) (source : v=8 ∨ v=17)
    (bound : x≤18) (bit : b≤1)
    (emitted : 16=(x+v/10)%10+(v+(x+b)/10)%10) :
    x=8 ∨ x=17 := by
  rcases source with rfl | rfl <;> omega

#print axioms first_reflected
#print axioms first_ten
#print axioms first_fourteen
#print axioms second_four_or_fourteen
#print axioms second_sixteen
#print axioms second_seventeen
#print axioms growing_fourteen
#print axioms growing_sixteen
end Direct196Overflow.COneAOneG47SecondJScalarDraft
