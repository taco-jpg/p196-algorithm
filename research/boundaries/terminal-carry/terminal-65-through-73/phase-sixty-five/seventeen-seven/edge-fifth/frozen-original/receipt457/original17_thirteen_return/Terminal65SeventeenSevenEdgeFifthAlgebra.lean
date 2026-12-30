import P196.W20ScalarT240.Terminal65SeventeenSevenSmallFifthAlgebra

namespace W20ScalarT240.Terminal65SeventeenSevenEdgeFifth
open Terminal76Boundary Terminal65SeventeenSevenSmallFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def EdgeSelected (x e g : Nat) (q : List Nat) : Prop :=
  (x=7 ∧ e=0 ∧ g=0 ∧ q=[12,14,11,9]) ∨
  (x=8 ∧ e=1 ∧ g=1 ∧ q=[12,14,11,7]) ∨
  (x=15 ∧ e=1 ∧ g=1 ∧ q=[12,14,13,8]) ∨
  (x=16 ∧ e=0 ∧ g=0 ∧ q=[12,14,13,9])

private instance (x e g : Nat) (q : List Nat) : Decidable (EdgeSelected x e g q) := by
  unfold EdgeSelected
  infer_instance

def EdgeGate (x : Nat) (e f g h k : Fin 2) : Prop :=
  ((row67 x e f).getD 4 0+g.val)/10=1 →
  ((row69 x e f g h).getD 3 0+k.val)/10=0 →
  EdgeSelected x e.val g.val (row69 x e f g h)

private instance (x : Nat) (e f g h k : Fin 2) : Decidable (EdgeGate x e f g h k) := by
  unfold EdgeGate
  infer_instance

set_option synthInstance.maxSize 65536 in
private theorem low_checked : ∀ i : Fin 2, ∀ e f g h k : Fin 2,
    EdgeGate (7+i.val) e f g h k := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
private theorem high_checked : ∀ i : Fin 3, ∀ e f g h k : Fin 2,
    EdgeGate (15+i.val) e f g h k := by
  decide +kernel

theorem edge_certificate (x : Nat)
    (hx : x=7 ∨ x=8 ∨ x=15 ∨ x=16 ∨ x=17)
    (e f g h k : Fin 2) : EdgeGate x e f g h k := by
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact low_checked (0 : Fin 2) e f g h k
  · exact low_checked (1 : Fin 2) e f g h k
  · exact high_checked (0 : Fin 3) e f g h k
  · exact high_checked (1 : Fin 3) e f g h k
  · exact high_checked (2 : Fin 3) e f g h k

theorem fifteen_rows : ∀ f h : Fin 2,
    row66 15 (1 : Fin 2)=[11,15,15,16,11] ∧
    row67 15 (1 : Fin 2) f=[11,8,12,13,9] ∧
    row68 15 (1 : Fin 2) f (1 : Fin 2)=[3,18,5,8,0] ∧
    row69 15 (1 : Fin 2) f (1 : Fin 2) h=[12,14,13,8] := by
  decide +kernel

theorem sixth67_eleven_image (u f : Nat) :
    (step 66 [11,15,15,16,11,u] f).getD 5 0=
      (u+1)%10+(11+(u+f)/10)%10 := by
  rfl

theorem middle_eleven_bound (u f : Nat) (hu : u≤18) (hf : f≤1) :
    (u+1)%10+(11+(u+f)/10)%10≤11 := by
  have quotient : (u+f)/10≤1 := by omega
  have cases : (u+f)/10=0 ∨ (u+f)/10=1 := by omega
  have reduced : (11+(u+f)/10)%10=1+(u+f)/10 := by
    rcases cases with hzero | hone
    · simp only [hzero]
    · simp only [hone]
  have remainder : (u+1)%10<10 := Nat.mod_lt _ (by decide)
  rw [reduced]
  omega

#print axioms edge_certificate
#print axioms fifteen_rows
#print axioms sixth67_eleven_image
#print axioms middle_eleven_bound
end W20ScalarT240.Terminal65SeventeenSevenEdgeFifth
