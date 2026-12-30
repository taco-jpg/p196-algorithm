import P196.W20ScalarT240.Terminal29ThirteenSixteenFifthAlgebra

namespace W20ScalarT240.Terminal33SevenTwelveEightSmallFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem profile_eight_nine_cut_zero (u x a b c v w : Nat)
    (q38 q39 q40 q41 : List Nat)
    (p : Terminal37TripleFuture.Profile u x a b c v w q38 q39 q40 q41)
    (hu : u=0) (hx : x=8 ∨ x=9) : a=0 := by
  rcases p.2.2 with low | high
  · rcases low.2.1 with small | eight
    · omega
    · exact eight.2
  · exact high.2.2.2.1

def row34 (z a : Nat) : List Nat := (step 33 [10,7,12,8,z] a).take 5
def row35 (z a b : Nat) : List Nat := (step 34 (row34 z a) b).take 5
def row36 (z a b c : Nat) : List Nat := (step 35 (row35 z a b) c).take 5
def row37 (z a b c d : Nat) : List Nat := (step 36 (row36 z a b c) d).take 4

def Selection (z a c e third fourth : Nat) : Prop :=
  z=3 ∧ third=9 ∧
  ((a=0 ∧ c=1 ∧ fourth=7) ∨
    (a=1 ∧ fourth=8+c ∧ (c=1 → e=0)))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z a c e third fourth : Nat) :
    Decidable (Selection z a c e third fourth) := by
  unfold Selection
  infer_instance

def Gate (z : Nat) (a b c d e : Fin 2) : Prop :=
  ((row37 z a.val b.val c.val d.val).getD 3 0+e.val)/10=0 →
  Selection z a.val c.val e.val
    ((row37 z a.val b.val c.val d.val).getD 2 0)
    ((row37 z a.val b.val c.val d.val).getD 3 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Nat) (a b c d e : Fin 2) :
    Decidable (Gate z a b c d e) := by
  unfold Gate
  infer_instance

private theorem cell2 : ∀ a b c d e : Fin 2, Gate 2 a b c d e := by
  decide +kernel
private theorem cell3 : ∀ a b c d e : Fin 2, Gate 3 a b c d e := by
  decide +kernel
private theorem cell4 : ∀ a b c d e : Fin 2, Gate 4 a b c d e := by
  decide +kernel

theorem certificate (z : Fin 19) (a b c d e : Fin 2)
    (small : z.val=2 ∨ z.val=3 ∨ z.val=4)
    (gate : ((row37 z.val a.val b.val c.val d.val).getD 3 0+e.val)/10=0) :
    Selection z.val a.val c.val e.val
      ((row37 z.val a.val b.val c.val d.val).getD 2 0)
      ((row37 z.val a.val b.val c.val d.val).getD 3 0) := by
  rcases small with hz | hz | hz
  · simpa only [hz] using cell2 a b c d e (by simpa only [hz] using gate)
  · simpa only [hz] using cell3 a b c d e (by simpa only [hz] using gate)
  · simpa only [hz] using cell4 a b c d e (by simpa only [hz] using gate)

theorem selection_values (z a c e third fourth : Nat)
    (cb : c≤1) (p : Selection z a c e third fourth) :
    z=3 ∧ third=9 ∧ (fourth=7 ∨ fourth=8 ∨ fourth=9) := by
  refine ⟨p.1,p.2.1,?_⟩
  rcases p.2.2 with low | high
  · exact Or.inl low.2.2
  · omega

#print axioms profile_eight_nine_cut_zero
#print axioms certificate
#print axioms selection_values
end W20ScalarT240.Terminal33SevenTwelveEightSmallFifth
