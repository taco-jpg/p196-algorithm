import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65SeventeenSevenSmallFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (x : Nat) (e : Fin 2) : List Nat :=
  (step 65 [5,17,17,7,x] e.val).take 5
def row67 (x : Nat) (e f : Fin 2) : List Nat :=
  (step 66 (row66 x e) f.val).take 5
def row68 (x : Nat) (e f g : Fin 2) : List Nat :=
  (step 67 (row67 x e f) g.val).take 5
def row69 (x : Nat) (e f g h : Fin 2) : List Nat :=
  (step 68 (row68 x e f g) h.val).take 4

def Selected (x e g k : Nat) (q : List Nat) : Prop :=
  (x=9 ∧ e=0 ∧ q=[12,14,11,8+g] ∧ (g=1 → k=0)) ∨
  (x=11 ∧ e=0 ∧ g=1 ∧ q=[12,14,13,8]) ∨
  (((x=11 ∧ e=1 ∧ g=0) ∨ (x=13 ∧ e=1 ∧ g=1)) ∧
    q=[12,14,13,9] ∧ k=0)

private instance (x e g k : Nat) (q : List Nat) : Decidable (Selected x e g k q) := by
  unfold Selected
  infer_instance

def Gate (x : Nat) (e f g h k : Fin 2) : Prop :=
  ((row67 x e f).getD 4 0+g.val)/10=1 →
  ((row69 x e f g h).getD 3 0+k.val)/10=0 →
  Selected x e.val g.val k.val (row69 x e f g h)

private instance (x : Nat) (e f g h k : Fin 2) : Decidable (Gate x e f g h k) := by
  unfold Gate
  infer_instance

set_option synthInstance.maxSize 65536 in
private theorem checked : ∀ i : Fin 6, ∀ e f g h k : Fin 2,
    Gate (9+i.val) e f g h k := by
  decide +kernel

theorem certificate (x : Nat) (lower : 9≤x) (upper : x≤14)
    (e f g h k : Fin 2) : Gate x e f g h k := by
  have small : x-9<6 := by omega
  have offset : 9+(x-9)=x := by omega
  have result := checked ⟨x-9,small⟩ e f g h k
  change Gate (9+(x-9)) e f g h k at result
  simpa only [offset] using result

theorem eleven_rows : ∀ f h : Fin 2,
    row66 11 (0 : Fin 2)=[11,15,15,16,2] ∧
    row67 11 (0 : Fin 2) f=[11,8,12,13,9] ∧
    row68 11 (0 : Fin 2) f (1 : Fin 2)=[3,18,5,8,0] ∧
    row69 11 (0 : Fin 2) f (1 : Fin 2) h=[12,14,13,8] := by
  decide +kernel

theorem sixth66_image (s e : Nat) :
    (step 65 [5,17,17,7,11,s] e).getD 5 0=
      (s+1)%10+(s+e)%10 := by
  rfl

theorem sixth67_image (u f : Nat) :
    (step 66 [11,15,15,16,2,u] f).getD 5 0=
      u%10+(2+(u+f)/10)%10 := by
  rfl

theorem sixth68_image (v g : Nat) :
    (step 67 [11,8,12,13,9,v] g).getD 5 0=
      (v+1)%10+(v+g)%10 := by
  rfl

theorem fifth69_image (w h : Nat) :
    (step 68 [3,18,5,8,0,w] h).getD 4 0=
      w%10+((w+h)/10)%10 := by
  change w%10+(0+(w+h)/10)%10=w%10+((w+h)/10)%10
  rw [Nat.zero_add]

theorem middle_bound (u f : Nat) (hu : u≤18) (hf : f≤1) :
    u%10+(2+(u+f)/10)%10=u%10+2+(u+f)/10 ∧
    u%10+2+(u+f)/10≤12 := by
  have quotient : (u+f)/10≤1 := by omega
  have reduced : (2+(u+f)/10)%10=2+(u+f)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have remainder : u%10<10 := Nat.mod_lt _ (by decide)
  rw [reduced]
  omega

theorem final_bound (v g h : Nat) (hv : v≤12) (hg : g≤1) (hh : h≤1)
    (middle : (v+g)/10=1) :
    let w := (v+1)%10+(v+g)%10
    w≤6 ∧ (w+h)/10=0 ∧ w%10+((w+h)/10)%10≤6 := by
  have lower : 9≤v := by omega
  have values : v=9 ∨ v=10 ∨ v=11 ∨ v=12 := by omega
  have bits : g=0 ∨ g=1 := by omega
  have small : (v+1)%10+(v+g)%10≤6 := by
    rcases values with rfl | rfl | rfl | rfl <;>
      rcases bits with rfl | rfl <;> omega
  dsimp only
  have zero : ((v+1)%10+(v+g)%10+h)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have reduced : ((v+1)%10+(v+g)%10)%10=(v+1)%10+(v+g)%10 :=
    Nat.mod_eq_of_lt (by omega)
  exact ⟨small,zero,by rw [zero,reduced]; omega⟩

#print axioms certificate
#print axioms eleven_rows
#print axioms sixth66_image
#print axioms sixth67_image
#print axioms sixth68_image
#print axioms fifth69_image
#print axioms middle_bound
#print axioms final_bound
end W20ScalarT240.Terminal65SeventeenSevenSmallFifth
