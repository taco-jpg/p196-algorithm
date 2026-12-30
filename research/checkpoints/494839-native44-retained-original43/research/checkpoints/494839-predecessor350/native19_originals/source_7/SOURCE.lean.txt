import P196.W20ScalarT240.Terminal49HighTenElevenSixthAlgebra

namespace W20ScalarT240.Terminal49HighTenElevenSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def source49 (m : Fin 2) (z : Fin 19) : List Nat :=
  [10,3,9,13,9,14+4*m.val,z.val]
def row50 (m : Fin 2) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 (source49 m z) a.val).take 7
def row51 (m : Fin 2) (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 m z a) b.val).take 7
def row52 (m : Fin 2) (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 m z a b) c.val).take 7
def row53 (m : Fin 2) (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 52 (row52 m z a b c) d.val).take 6

def u (z a : Nat) : Nat := (z+1)%10+(z+a)%10
def v (m z a b : Nat) : Nat :=
  (u z a+m)%10+(9+9*m+(u z a+b)/10)%10
def w (m z a b c : Nat) : Nat :=
  v m z a b%10+(v m z a b+c)%10
def target (m z a b c : Nat) : Nat := (w m z a b c+1)%10+9

def Selection (m z a b c d : Nat) : Prop :=
  (m=0 ∧ ((z=0 ∧ a=0) ∨ (z=0 ∧ a=1) ∨
    (z=1 ∧ a=0) ∨ (z=1 ∧ a=1) ∨ (z=2 ∧ a=0))) ∨
  (m=1 ∧ ((z=9 ∧ a=1 ∧ c=1 ∧ d=0) ∨ z=10 ∨ z=11 ∨
    (z=12 ∧ a=0) ∨ (z=14 ∧ a=0 ∧ b=1 ∧ c=1 ∧ d=0) ∨
    (z=14 ∧ a=1) ∨ z=15 ∨ z=16))

def Profile (m : Fin 2) (z : Fin 19) (a b c d : Fin 2) : Prop :=
  Selection m.val z.val a.val b.val c.val d.val ∧
  row50 m z a=[0,8,9,7,0,9+9*m.val,u z.val a.val] ∧
  row51 m z a b=[6,8,17,16,7,9,v m.val z.val a.val b.val] ∧
  row52 m z a b c=[13,17,15,13,16,9,w m.val z.val a.val b.val c.val] ∧
  row53 m z a b c d=[12,14,10,11,6,target m.val z.val a.val b.val c.val] ∧
  w m.val z.val a.val b.val c.val≤9 ∧
  9≤target m.val z.val a.val b.val c.val ∧
  target m.val z.val a.val b.val c.val≤18 ∧
  (w m.val z.val a.val b.val c.val=9 →
    c.val=1 ∧ d.val=0 ∧ (v m.val z.val a.val b.val=9 ∨
      v m.val z.val a.val b.val=14))

private def Gate (m : Fin 2) (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=m.val →
  (m.val=0 → ((row50 m z a).getD 6 0+b.val)/10=0) →
  ((row51 m z a b).getD 6 0+c.val)/10=1 →
  ((row52 m z a b c).getD 6 0+d.val)/10=0 →
  Profile m z a b c d

set_option synthInstance.maxSize 4096 in
private instance (m : Fin 2) (z : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate m z a b c d) := by
  unfold Gate Profile Selection
  infer_instance

/-- Only the new seventh column is tested. The sixth-column correlations
are premises supplied by the already accepted actual profile. -/
theorem certificate :
    ∀ m : Fin 2, ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate m z a b c d := by
  decide +kernel

theorem selected_source (m z a b c d : Nat) (h : Selection m z a b c d) :
    (m=0 → z ∈ [0,1,2]) ∧ (m=1 → z ∈ [9,10,11,12,14,15,16]) := by
  rcases h with ⟨hm,hz⟩ | ⟨hm,hz⟩
  · constructor
    · intro _
      rcases hz with hz | hz | hz | hz | hz <;> simp_all
    · intro h1
      omega
  · constructor
    · intro h0
      omega
    · intro _
      rcases hz with hz | hz | hz | hz | hz | hz | hz | hz <;> simp_all

theorem target_nine (m z a b c : Nat) (hw : w m z a b c≤9)
    (ht : target m z a b c=9) : w m z a b c=9 := by
  unfold target at ht
  omega

#print axioms certificate
#print axioms selected_source
#print axioms target_nine
end W20ScalarT240.Terminal49HighTenElevenSeventh
