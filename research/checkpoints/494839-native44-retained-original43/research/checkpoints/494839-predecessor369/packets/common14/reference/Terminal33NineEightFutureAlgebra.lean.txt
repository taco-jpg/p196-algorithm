import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal33NineEightFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row34 (a : Fin 2) : List Nat :=
  (step 33 [10,1,2,11,9,8] a.val).take 6
def row35 (a b : Fin 2) : List Nat :=
  (step 34 (row34 a) b.val).take 6
def row36 (a b c : Fin 2) : List Nat :=
  (step 35 (row35 a b) c.val).take 6
def row37 (a b c d : Fin 2) : List Nat :=
  (step 36 (row36 a b c) d.val).take 5
def row38 (a b c d e : Fin 2) : List Nat :=
  (step 37 (row37 a b c d) e.val).take 5
def row39 (a b c d e f : Fin 2) : List Nat :=
  (step 38 (row38 a b c d e) f.val).take 5
def row40 (a b c d e f g : Fin 2) : List Nat :=
  (step 39 (row39 a b c d e f) g.val).take 5
def row41 (a b c d e f g h : Fin 2) : List Nat :=
  (step 40 (row40 a b c d e f g) h.val).take 4

def Branches (a c e g h j : Nat) (q38 q39 q40 q41 : List Nat) : Prop :=
  (a=0 ∧ c=0 ∧ e=0 ∧ g=1 ∧ j=1 ∧
    q38=[6,12,8,2,1] ∧ q39=[10,9,11,10,3] ∧
    q40=[2,0,4,1,8] ∧ q41=[2,4,5,9]) ∨
  (a=0 ∧ c=0 ∧ e=1 ∧ g=0 ∧
    q38=[6,12,8,2,2] ∧ q39=[10,9,11,10,4] ∧
    q40=[2,0,4,1,9] ∧ q41=[2,4,5,10+h]) ∨
  (a=1 ∧ c=0 ∧ e=1 ∧ g=0 ∧ j=1 ∧
    q38=[6,12,8,2,6] ∧ q39=[10,9,11,10,8] ∧
    q40=[2,0,4,1,17] ∧ q41=[2,4,5,9]) ∨
  (a=1 ∧ c=0 ∧ e=1 ∧ g=1 ∧
    q38=[6,12,8,2,6] ∧ q39=[10,9,11,10,8] ∧
    q40=[2,0,4,1,18] ∧ q41=[2,4,5,10]) ∨
  (a=1 ∧ c=1 ∧ e=0 ∧ g=0 ∧
    q38=[6,12,8,2,7] ∧ q39=[10,9,11,10,9] ∧
    q40=[2,0,4,1,9] ∧ q41=[2,4,5,10+h])

def Profile (a c e g h j : Nat) (q34 q35 q36 q37 q38 q39 q40 q41 : List Nat) : Prop :=
  q34=[1,3,5,2,9,17+a] ∧ q35=[6,4,8,7,12,7+a] ∧
  q36=[13,8,16,15,4,15+2*a+c] ∧ q37=[12,15,13,10,10+2*a+c] ∧
  Branches a c e g h j q38 q39 q40 q41

private def Gate (a b c d e f g h j : Fin 2) : Prop :=
  (row41 a b c d e f g h).take 3=[2,4,5] →
  ((row41 a b c d e f g h).getD 3 0+j.val)/10=1 →
  Profile a.val c.val e.val g.val h.val j.val
    (row34 a) (row35 a b) (row36 a b c) (row37 a b c d)
    (row38 a b c d e) (row39 a b c d e f)
    (row40 a b c d e f g) (row41 a b c d e f g h)

set_option synthInstance.maxSize 1024 in
private noncomputable instance (a c e g h j : Nat)
    (q34 q35 q36 q37 q38 q39 q40 q41 : List Nat) :
    Decidable (Profile a c e g h j q34 q35 q36 q37 q38 q39 q40 q41) := by
  unfold Profile Branches
  infer_instance

private noncomputable instance (a b c d e f g h j : Fin 2) :
    Decidable (Gate a b c d e f g h j) := by
  unfold Gate
  infer_instance

private theorem cell_000 : ∀ b d f g h j : Fin 2,
    Gate 0 b 0 d 0 f g h j := by
  decide +kernel

private theorem cell_001 : ∀ b d f g h j : Fin 2,
    Gate 0 b 0 d 1 f g h j := by
  decide +kernel

private theorem cell_010 : ∀ b d f g h j : Fin 2,
    Gate 0 b 1 d 0 f g h j := by
  decide +kernel

private theorem cell_011 : ∀ b d f g h j : Fin 2,
    Gate 0 b 1 d 1 f g h j := by
  decide +kernel

private theorem cell_100 : ∀ b d f g h j : Fin 2,
    Gate 1 b 0 d 0 f g h j := by
  decide +kernel

private theorem cell_101 : ∀ b d f g h j : Fin 2,
    Gate 1 b 0 d 1 f g h j := by
  decide +kernel

private theorem cell_110 : ∀ b d f g h j : Fin 2,
    Gate 1 b 1 d 0 f g h j := by
  decide +kernel

private theorem cell_111 : ∀ b d f g h j : Fin 2,
    Gate 1 b 1 d 1 f g h j := by
  decide +kernel

private theorem bit_values : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel

theorem certificate (a b c d e f g h j : Fin 2)
    (coarse : (row41 a b c d e f g h).take 3=[2,4,5])
    (gate : ((row41 a b c d e f g h).getD 3 0+j.val)/10=1) :
    Profile a.val c.val e.val g.val h.val j.val
      (row34 a) (row35 a b) (row36 a b c) (row37 a b c d)
      (row38 a b c d e) (row39 a b c d e f)
      (row40 a b c d e f g) (row41 a b c d e f g h) := by
  rcases bit_values a with rfl | rfl <;>
    rcases bit_values c with rfl | rfl <;>
    rcases bit_values e with rfl | rfl
  · exact cell_000 b d f g h j coarse gate
  · exact cell_001 b d f g h j coarse gate
  · exact cell_010 b d f g h j coarse gate
  · exact cell_011 b d f g h j coarse gate
  · exact cell_100 b d f g h j coarse gate
  · exact cell_101 b d f g h j coarse gate
  · exact cell_110 b d f g h j coarse gate
  · exact cell_111 b d f g h j coarse gate

private theorem add_ten_cover (h : Nat) (hb : h≤1) : 10+h∈[9,10,11] := by
  have choice : h=0 ∨ h=1 := by omega
  rcases choice with rfl | rfl <;> simp

theorem fourth_values (a c e g h j : Nat) (q34 q35 q36 q37 q38 q39 q40 q41 : List Nat)
    (p : Profile a c e g h j q34 q35 q36 q37 q38 q39 q40 q41) (hh : h≤1) :
    q41.getD 3 0∈[9,10,11] := by
  obtain ⟨_,_,_,_,branches⟩ := p
  rcases branches with one | two | three | four | five
  · rw [one.2.2.2.2.2.2.2.2]
    simp
  · rw [two.2.2.2.2.2.2.2]
    exact add_ten_cover h hh
  · rw [three.2.2.2.2.2.2.2.2]
    simp
  · rw [four.2.2.2.2.2.2.2]
    simp
  · rw [five.2.2.2.2.2.2.2]
    exact add_ten_cover h hh

private theorem eleven_of_last (q : List Nat) (v : Nat)
    (row : q=[2,4,5,v]) (value : q.getD 3 0=11) : v=11 := by
  rw [row] at value
  exact value

theorem eleven_preimage (a c e g h j : Nat) (q34 q35 q36 q37 q38 q39 q40 q41 : List Nat)
    (p : Profile a c e g h j q34 q35 q36 q37 q38 q39 q40 q41)
    (eleven : q41.getD 3 0=11) :
    h=1 ∧ q40=[2,0,4,1,9] := by
  obtain ⟨_,_,_,_,branches⟩ := p
  rcases branches with one | two | three | four | five
  · have bad := eleven_of_last _ _ one.2.2.2.2.2.2.2.2 eleven
    exact False.elim ((by decide : (9:Nat)≠11) bad)
  · have last := eleven_of_last _ _ two.2.2.2.2.2.2.2 eleven
    exact ⟨by omega,two.2.2.2.2.2.2.1⟩
  · have bad := eleven_of_last _ _ three.2.2.2.2.2.2.2.2 eleven
    exact False.elim ((by decide : (9:Nat)≠11) bad)
  · have bad := eleven_of_last _ _ four.2.2.2.2.2.2.2 eleven
    exact False.elim ((by decide : (10:Nat)≠11) bad)
  · have last := eleven_of_last _ _ five.2.2.2.2.2.2.2 eleven
    exact ⟨by omega,five.2.2.2.2.2.2.1⟩

#print axioms certificate
#print axioms fourth_values
#print axioms eleven_preimage
end W20ScalarT240.Terminal33NineEightFuture
