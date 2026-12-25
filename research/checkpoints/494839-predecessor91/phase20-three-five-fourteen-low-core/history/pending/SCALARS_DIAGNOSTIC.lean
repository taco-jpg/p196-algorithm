import Std

/-! Original18/19 scalar obligations for the retained R5 ancestry argument.
These finite implications do not assert the unfinished actual-cap adapter. -/
namespace W20ScalarT240.R5AncestryScalars
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem phase19_high_fourth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=1 →
    (p.val+1)%10+(p.val+c.val)%10=3 →
    p.val=11 ∧ c.val=0 := by
  decide +kernel

theorem phase19_high_fifth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=0 →
    ((p.val+1)%10+(p.val+c.val)%10=3 ∨
      (p.val+1)%10+(p.val+c.val)%10=12) →
    (p.val=1 ∧ c.val=0) ∨ (p.val=5 ∧ c.val=1) := by
  decide +kernel

theorem phase19_high_sixth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=1 →
    (p.val%10+(p.val+c.val)%10=5 ∨
      p.val%10+(p.val+c.val)%10=14) →
    (p.val=12 ∧ c.val=1) ∨ (p.val=17 ∧ c.val=0) := by
  decide +kernel

theorem phase18_high_fourth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+1)%10+(17+(p.val+c.val)/10)%10=11 →
    p.val=3 ∨ p.val=12 := by
  decide +kernel

theorem phase18_high_fifth_not_one : ∀ p q : Fin 19, ∀ c : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+1)/10)%10+(p.val+(q.val+c.val)/10)%10≠1 := by
  decide +kernel

theorem phase18_high_fifth : ∀ p q : Fin 19, ∀ c : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+1)/10)%10+(p.val+(q.val+c.val)/10)%10=5 →
    q.val=2 ∨ q.val=11 := by
  decide +kernel

theorem phase18_high_sixth_upper : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=2 ∨ p.val=11) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10≤12 := by
  decide +kernel

theorem phase18_high_sixth_twelve : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=2 ∨ p.val=11) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10=12 →
    p.val=2 ∧ q.val=9 ∧ c.val=1 ∧
      (q.val+(p.val+l.val)/10)/10=0 := by
  decide +kernel

#print axioms phase19_high_fourth
#print axioms phase19_high_fifth
#print axioms phase19_high_sixth
#print axioms phase18_high_fourth
#print axioms phase18_high_fifth_not_one
#print axioms phase18_high_fifth
#print axioms phase18_high_sixth_upper
#print axioms phase18_high_sixth_twelve

end W20ScalarT240.R5AncestryScalars
