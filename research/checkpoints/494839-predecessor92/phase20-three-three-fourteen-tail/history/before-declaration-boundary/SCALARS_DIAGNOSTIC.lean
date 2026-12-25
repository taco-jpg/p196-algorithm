import Std
namespace R5TailScalars
theorem low19_carry_three : ∀ c : Fin 2,
    9+(9+c.val)%10=9 → c.val=1 := by
  decide +kernel
theorem low19_fourth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=1 →
    p.val%10+(p.val+c.val)%10=3 →
    p.val=11 ∧ c.val=1 := by
  decide +kernel
theorem low19_fifth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=1 →
    (p.val+1)%10+(p.val+c.val)%10=3 →
    p.val=11 ∧ c.val=0 := by
  decide +kernel
theorem low19_sixth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=0 →
    ((p.val+1)%10+(p.val+c.val)%10=5 ∨
      (p.val+1)%10+(p.val+c.val)%10=14) →
    (p.val=2 ∧ c.val=0) ∨ (p.val=6 ∧ c.val=1) := by
  decide +kernel
theorem low19_seventh : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=1 →
    (p.val%10+(p.val+c.val)%10=2 ∨
      p.val%10+(p.val+c.val)%10=11) →
    (p.val=11 ∧ c.val=0) ∨ (p.val=15 ∧ c.val=1) := by
  decide +kernel
theorem low19_eighth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+c.val)/10=0 →
    ((p.val+1)%10+(p.val+c.val)%10=7 ∨
      (p.val+1)%10+(p.val+c.val)%10=16) →
    (p.val=3 ∧ c.val=0) ∨ (p.val=7 ∧ c.val=1) := by
  decide +kernel
theorem low18_fourth : ∀ p : Fin 19, ∀ c : Fin 2,
    (p.val+1)%10+(12+(p.val+c.val)/10)%10=11 →
    p.val=8 ∨ p.val=17 := by
  decide +kernel
theorem low18_fifth : ∀ p q : Fin 19, ∀ c : Fin 2,
    (p.val=8 ∨ p.val=17) →
    (q.val+(p.val+1)/10)%10+(p.val+(q.val+c.val)/10)%10=11 →
    q.val=3 ∨ q.val=12 := by
  decide +kernel
theorem low18_sixth_two : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10=2 →
    p.val=12 ∧ q.val=9 ∧ c.val=0 ∧
      (q.val+(p.val+l.val)/10)/10=1 := by
  decide +kernel
theorem low18_sixth_six : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10=6 →
    q.val=3 ∨ q.val=12 := by
  decide +kernel
theorem low18_seventh_upper : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10≤13 := by
  decide +kernel
theorem low18_seventh_eleven : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=3 ∨ p.val=12) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10=11 →
    q.val=8 ∨ q.val=17 := by
  decide +kernel
theorem low18_eighth_not_three : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=8 ∨ p.val=17) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10≠3 := by
  decide +kernel
theorem low18_eighth_seven : ∀ p q : Fin 19, ∀ c l : Fin 2,
    (p.val=8 ∨ p.val=17) →
    (q.val+(p.val+l.val)/10)%10+(p.val+(q.val+c.val)/10)%10=7 →
    p.val=17 ∧ q.val=9 ∧ c.val=0 ∧
      (q.val+(p.val+l.val)/10)/10=1 := by
  decide +kernel
#print axioms low19_carry_three
#print axioms low19_fourth
#print axioms low19_fifth
#print axioms low19_sixth
#print axioms low19_seventh
#print axioms low19_eighth
#print axioms low18_fourth
#print axioms low18_fifth
#print axioms low18_sixth_two
#print axioms low18_sixth_six
#print axioms low18_seventh_upper
#print axioms low18_seventh_eleven
#print axioms low18_eighth_not_three
#print axioms low18_eighth_seven
end R5TailScalars
