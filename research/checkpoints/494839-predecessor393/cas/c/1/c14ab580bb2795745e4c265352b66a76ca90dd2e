import P196.W20ScalarT240.Terminal55SevenFifthAlgebra

namespace W20ScalarT240.Terminal55SevenSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def sixth56 (z a : Nat) : Nat := (z+1)%10+(z+a)%10
def fifth57 (v u b : Nat) : Nat := u%10+v+(u+b)/10

def row56 (m y : Nat) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 55 [7,6,7,m,y,z.val] a.val).take 6

def moving57 (v : Nat) (u : Fin 19) (b : Fin 2) : List Nat :=
  (step 56 [14,12,15,9,v,u.val] b.val).take 5

def SourceSeed (m y v h : Nat) : Prop :=
  ((m=9 ∧ h=1) ∨ (m=14 ∧ h=0)) ∧
  ((y=11 ∧ v=3) ∨ (y=13 ∧ v=7))

private def SourceGate (m y h v : Nat) (z : Fin 19) (a : Fin 2) : Prop :=
  (z.val+a.val)/10=h →
  row56 m y z a=[14,12,15,9,v,sixth56 z.val a.val]

private noncomputable instance (m y h v : Nat) (z : Fin 19) (a : Fin 2) :
    Decidable (SourceGate m y h v z a) := by
  unfold SourceGate
  infer_instance

private theorem nine_eleven_gate : ∀ z : Fin 19, ∀ a : Fin 2,
    SourceGate 9 11 1 3 z a := by
  decide +kernel

private theorem nine_thirteen_gate : ∀ z : Fin 19, ∀ a : Fin 2,
    SourceGate 9 13 1 7 z a := by
  decide +kernel

private theorem fourteen_eleven_gate : ∀ z : Fin 19, ∀ a : Fin 2,
    SourceGate 14 11 0 3 z a := by
  decide +kernel

private theorem fourteen_thirteen_gate : ∀ z : Fin 19, ∀ a : Fin 2,
    SourceGate 14 13 0 7 z a := by
  decide +kernel

theorem source_certificate (m y v h : Nat) (z : Fin 19) (a : Fin 2)
    (seed : SourceSeed m y v h) (link : (z.val+a.val)/10=h) :
    row56 m y z a=[14,12,15,9,v,sixth56 z.val a.val] := by
  rcases seed with ⟨hm,hy⟩
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact nine_eleven_gate z a link
    · exact nine_thirteen_gate z a link
  · rcases hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fourteen_eleven_gate z a link
    · exact fourteen_thirteen_gate z a link

theorem sixth_bound (z a : Nat) : sixth56 z a≤18 := by
  have h1 := Nat.mod_lt (z+1) (by decide : 0<10)
  have h2 := Nat.mod_lt (z+a) (by decide : 0<10)
  unfold sixth56
  omega

private theorem moving_three : ∀ u : Fin 19, ∀ b : Fin 2,
    moving57 3 u b=[8,9,5,13,fifth57 3 u.val b.val] := by
  decide +kernel

private theorem moving_seven : ∀ u : Fin 19, ∀ b : Fin 2,
    moving57 7 u b=[8,9,5,17,fifth57 7 u.val b.val] := by
  decide +kernel

theorem moving_certificate (v : Nat) (u : Fin 19) (b : Fin 2)
    (hv : v=3 ∨ v=7) :
    moving57 v u b=[8,9,5,10+v,fifth57 v u.val b.val] := by
  rcases hv with rfl | rfl
  · exact moving_three u b
  · exact moving_seven u b

def ThirteenBounds (u e : Nat) : Prop :=
  (u≤6 ∨ (10≤u ∧ u≤15)) ∧ ((u=6 ∨ u=15) → e=0)

def SeventeenBounds (u e : Nat) : Prop :=
  ((2≤u ∧ u≤9) ∨ (11≤u ∧ u≤18)) ∧ ((u=2 ∨ u=11) → e=1)

private def ThirteenGate (u : Fin 19) (b e : Fin 2) : Prop :=
  (fifth57 3 u.val b.val+e.val)/10=0 → ThirteenBounds u.val e.val

private noncomputable instance (u : Fin 19) (b e : Fin 2) :
    Decidable (ThirteenGate u b e) := by
  unfold ThirteenGate ThirteenBounds
  infer_instance

private def SeventeenGate (u : Fin 19) (b e : Fin 2) : Prop :=
  (fifth57 7 u.val b.val+e.val)/10=1 → SeventeenBounds u.val e.val

private noncomputable instance (u : Fin 19) (b e : Fin 2) :
    Decidable (SeventeenGate u b e) := by
  unfold SeventeenGate SeventeenBounds
  infer_instance

private theorem thirteen_gate : ∀ u : Fin 19, ∀ b e : Fin 2, ThirteenGate u b e := by
  decide +kernel

private theorem seventeen_gate : ∀ u : Fin 19, ∀ b e : Fin 2, SeventeenGate u b e := by
  decide +kernel

theorem thirteen_bounds (u : Fin 19) (b e : Fin 2)
    (link : (fifth57 3 u.val b.val+e.val)/10=0) :
    ThirteenBounds u.val e.val := thirteen_gate u b e link

theorem seventeen_bounds (u : Fin 19) (b e : Fin 2)
    (link : (fifth57 7 u.val b.val+e.val)/10=1) :
    SeventeenBounds u.val e.val := seventeen_gate u b e link

def IncomingBounds (v u e : Nat) : Prop :=
  (v=3 ∧ ThirteenBounds u e) ∨ (v=7 ∧ SeventeenBounds u e)

#print axioms source_certificate
#print axioms sixth_bound
#print axioms moving_certificate
#print axioms thirteen_bounds
#print axioms seventeen_bounds
end W20ScalarT240.Terminal55SevenSixth
