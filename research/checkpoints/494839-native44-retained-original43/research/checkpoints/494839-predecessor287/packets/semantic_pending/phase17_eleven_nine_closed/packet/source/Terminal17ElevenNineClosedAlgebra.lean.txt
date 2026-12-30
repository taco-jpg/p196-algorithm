import P196.W20ScalarT240.Terminal17ElevenEarlySixthAlgebra

namespace W20ScalarT240.Terminal17ElevenNineClosed
open ExceptionalPrefix Terminal76Boundary Terminal17ElevenEarlySixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def Lower15Gate (i : Fin 2) (y : Fin 19) (e b : Fin 2) : Prop :=
  (y.val+e.val)/10=1-i.val →
  5≤(row15 i y e b).getD 6 0 ∧ (row15 i y e b).getD 6 0≤18 ∧
  row15 i y e b=[8,11,6,11,13,11,(row15 i y e b).getD 6 0]

private noncomputable instance (i : Fin 2) (y : Fin 19) (e b : Fin 2) :
    Decidable (Lower15Gate i y e b) := by
  unfold Lower15Gate
  infer_instance

private theorem lower_zero : ∀ y : Fin 19, ∀ e b : Fin 2, Lower15Gate 0 y e b := by
  decide +kernel

private theorem lower_one : ∀ y : Fin 19, ∀ e b : Fin 2, Lower15Gate 1 y e b := by
  decide +kernel

theorem row15_lower (i : Fin 2) (y : Fin 19) (e b : Fin 2)
    (gate13 : (y.val+e.val)/10=1-i.val) :
    5≤(row15 i y e b).getD 6 0 ∧ (row15 i y e b).getD 6 0≤18 ∧
    row15 i y e b=[8,11,6,11,13,11,(row15 i y e b).getD 6 0] := by
  rcases i with ⟨i,hi⟩
  have choices : i=0 ∨ i=1 := by omega
  rcases choices with rfl | rfl
  · exact lower_zero y e b gate13
  · exact lower_one y e b gate13

private def NineTailGate (n : Fin 19) (c d : Fin 2) : Prop :=
  5≤n.val → (n.val+c.val)/10=0 →
  ((step 16 ((step 15 [8,11,6,11,13,11,n.val] c.val).take 7) d.val).take 6).getD 5 0=9 →
  n.val=7 ∧ c.val=0 ∧
  (step 15 [8,11,6,11,13,11,n.val] c.val).take 7=[17,2,14,3,8,3,15]

private noncomputable instance (n : Fin 19) (c d : Fin 2) :
    Decidable (NineTailGate n c d) := by
  unfold NineTailGate
  infer_instance

private theorem nine_tail : ∀ n : Fin 19, ∀ c d : Fin 2, NineTailGate n c d := by
  decide +kernel

theorem nine_source_profile (i : Fin 2) (y : Fin 19) (e b c d : Fin 2)
    (gate13 : (y.val+e.val)/10=1-i.val)
    (gate15 : ((row15 i y e b).getD 6 0+c.val)/10=0)
    (h9 : (row17 i y e b c d).getD 5 0=9) :
    c.val=0 ∧ row15 i y e b=[8,11,6,11,13,11,7] ∧
      row16 i y e b c=[17,2,14,3,8,3,15] := by
  have lower := row15_lower i y e b gate13
  let n : Fin 19 := ⟨(row15 i y e b).getD 6 0,Nat.lt_succ_of_le lower.2.1⟩
  have q15 : row15 i y e b=[8,11,6,11,13,11,n.val] := lower.2.2
  have h9tail :
      ((step 16 ((step 15 [8,11,6,11,13,11,n.val] c.val).take 7) d.val).take 6).getD 5 0=9 := by
    simpa only [row17,row16,q15] using h9
  have p := nine_tail n c d lower.1 gate15 h9tail
  refine ⟨p.2.1,?_,?_⟩
  · have q := q15
    rw [p.1] at q
    exact q
  · change (step 15 (row15 i y e b) c.val).take 7=[17,2,14,3,8,3,15]
    rw [q15]
    exact p.2.2

theorem step16_seventh (z a : Nat) (hz : z≤18) (ha : a≤1) :
    (step 16 [17,2,14,3,8,3,15,z] a).getD 6 0=
      (z+1)%10+5+(z+a)/10 := by
  change (z+1)%10+(15+(z+a)/10)%10=(z+1)%10+5+(z+a)/10
  have q : (z+a)/10≤1 := by omega
  omega

#print axioms row15_lower
#print axioms nine_source_profile
#print axioms step16_seventh
end W20ScalarT240.Terminal17ElevenNineClosed
