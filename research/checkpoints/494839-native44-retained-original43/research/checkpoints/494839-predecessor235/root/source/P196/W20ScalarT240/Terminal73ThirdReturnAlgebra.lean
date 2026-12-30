import Std

/-! Upstream consequences of the uniform late-return cover. The three reverse
carries remain distinct. No search result supplies a premise. -/
namespace W20ScalarT240.Terminal73ThirdReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def Admissible (t : Nat) : Prop :=
  t = 0 ∨ t = 2 ∨ t = 4 ∨ t = 7 ∨ t = 11 ∨ t = 13 ∨ t = 16

def Equations (z b c t u v w : Nat) : Prop :=
  u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧
  b + 19 = 2*z + u ∧
  c = b % 10 + 6 + (b+v)/10 ∧
  (c+w)/10 = 1 ∧
  t = (c+1)%10 + (c+w)%10

def Profiles (z u v w t : Nat) : Prop :=
  (z = 11 → w = 1 ∧ t = 2*u) ∧
  (z = 12 → u = 0 ∧ w = 1 ∧ t = 4) ∧
  (z = 13 → u = 0 ∧ w = 0 ∧ t = 7) ∧
  (z = 14 → u = 0 ∧ w = 0 ∧ t = 11+2*v) ∧
  (z = 15 → u = 1 ∧ w = 1 ∧ t = 0) ∧
  (z = 16 → w = 1 ∧ t = 2+2*u)

theorem refine_profiles (z b c t u v w : Nat)
    (heq : Equations z b c t u v w) (hreturn : Admissible t) :
    Profiles z u v w t := by
  rcases heq with ⟨hu,hv,hw,hb,hc,hhead,ht⟩
  unfold Admissible at hreturn
  unfold Profiles
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro hz
  all_goals
    have bbound : b ≤ 14 := by omega
    have qbound : b / 10 ≤ 1 := by omega
    have qvbound : (b+v) / 10 ≤ 1 := by omega
    have qzero : 0 ≤ b / 10 := Nat.zero_le _
    have qvzero : 0 ≤ (b+v) / 10 := Nat.zero_le _
    have qcases : b / 10 = 0 ∨ b / 10 = 1 := by omega
    have qvcases : (b+v) / 10 = 0 ∨ (b+v) / 10 = 1 := by omega
    rcases qcases with qcase | qcase <;>
      rcases qvcases with qvcase | qvcase <;> omega

#print axioms refine_profiles
end W20ScalarT240.Terminal73ThirdReturn
