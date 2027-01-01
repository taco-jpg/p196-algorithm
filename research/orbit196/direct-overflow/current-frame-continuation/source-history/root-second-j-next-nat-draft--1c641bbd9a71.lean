import Lean
/-! SOURCE_ONLY_UNCOMPILED. New scalar continuation for the already saved
twelve N heads behind the complementary actual J6=15 ancestry.
The actual N attachment remains unfinished; no branch exclusion is claimed. -/
namespace Direct196Overflow.COneAOneG47SecondJNextDraft
set_option autoImplicit false

theorem flat_eight_or_seventeen
    (u x a b c : Nat) (bound : x≤18)
    (low : a≤1) (far : b≤1) (nextFar : c≤1)
    (output : u=8 ∨ u=17)
    (reverse : b=(x+c)/10)
    (emitted : u=(x+a)%10+(x+c)%10) :
    ((u=8 ∧ x+a=4+10*b ∧ c=a) ∨
     (u=17 ∧ x=8+10*b ∧ a+c=1)) ∧
    (x+a)/10=b := by
  have casesA : a=0 ∨ a=1 := by omega
  have casesB : b=0 ∨ b=1 := by omega
  rcases output with hu | hu <;>
    rcases casesA with ha | ha <;>
    rcases casesB with hb | hb <;>
    subst u <;> subst a <;> subst b <;> omega

#print axioms flat_eight_or_seventeen
end Direct196Overflow.COneAOneG47SecondJNextDraft
