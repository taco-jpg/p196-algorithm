import P196.W20ScalarT240.Terminal33SevenTwelveEightSmallFifthAlgebra
import P196.W20ScalarT240.Terminal41TripleFutureAlgebra

namespace W20ScalarT240.Terminal33SevenTwelveEightFiveFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem old_nine_ports (u x a b c v w : Nat)
    (q38 q39 q40 q41 : List Nat)
    (p : Terminal37TripleFuture.Profile u x a b c v w q38 q39 q40 q41)
    (hu : u=0) (hx : x=9) (cb : c≤1) (notBoth : ¬(v=1 ∧ w=1)) :
    v=1 ∧ w=0 ∧ a=0 ∧ b=1 ∧ c=0 ∧
    q38=[6,3,9] ∧ q39=[10,9,13] ∧ q40=[2,0,7] ∧ q41=[2,7] := by
  rcases p with ⟨wc,q38,low | high⟩
  · rcases low.2.1 with small | eight <;> omega
  · rcases high with ⟨vone,_u,_x,azero,bone,q39,q40,q41⟩
    have wle : w≤1 := by omega
    have wz : w=0 := by
      have choices : w=0 ∨ w=1 := by omega
      rcases choices with h | h
      · exact h
      · exact False.elim (notBoth ⟨vone,h⟩)
    have cz : c=0 := by omega
    refine ⟨vone,wz,azero,bone,cz,?_,q39,?_,?_⟩
    · simpa only [hu,hx,azero] using q38
    · simpa only [cz] using q40
    · simpa only [cz] using q41

def LateThird (x : Nat) : Prop := x=9 ∨ x=10 ∨ x=14 ∨ x=15

theorem cover_one_zero (x : Nat) (p : Terminal41TripleFuture.ThirdCover 1 0 x) :
    LateThird x := by
  unfold Terminal41TripleFuture.ThirdCover at p
  unfold LateThird
  omega

def row38 (t a : Nat) : List Nat := (step 37 [12,11,9,t] a).take 4
def row39 (t a b : Nat) : List Nat := (step 38 (row38 t a) b).take 4
def row40 (t a b c : Nat) : List Nat := (step 39 (row39 t a b) c).take 4
def row41 (t a b c d : Nat) : List Nat := (step 40 (row40 t a b c) d).take 3

def Selection (t a c x : Nat) : Prop :=
  (t=7 ∧ a=0 ∧ x=9+c) ∨
  (t=8 ∧ a=0 ∧ c=1 ∧ x=14) ∨
  (t=8 ∧ a=1 ∧ c=0 ∧ x=15)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (t a c x : Nat) : Decidable (Selection t a c x) := by
  unfold Selection
  infer_instance

private noncomputable instance (x : Nat) : Decidable (LateThird x) := by
  unfold LateThird
  infer_instance

def Gate (t : Nat) (a b c d : Fin 2) : Prop :=
  (t+a.val)/10=0 →
  ((row38 t a.val).getD 3 0+b.val)/10=1 →
  ((row39 t a.val b.val).getD 3 0+c.val)/10=0 →
  LateThird ((row41 t a.val b.val c.val d.val).getD 2 0) →
  Selection t a.val c.val ((row41 t a.val b.val c.val d.val).getD 2 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (t : Nat) (a b c d : Fin 2) : Decidable (Gate t a b c d) := by
  unfold Gate
  infer_instance

private theorem cell7 : ∀ a b c d : Fin 2, Gate 7 a b c d := by
  decide +kernel
private theorem cell8 : ∀ a b c d : Fin 2, Gate 8 a b c d := by
  decide +kernel
private theorem cell9 : ∀ a b c d : Fin 2, Gate 9 a b c d := by
  decide +kernel

theorem certificate (t : Fin 10) (a b c d : Fin 2)
    (small : t.val=7 ∨ t.val=8 ∨ t.val=9) : Gate t.val a b c d := by
  rcases small with h | h | h
  · simpa only [h] using cell7 a b c d
  · simpa only [h] using cell8 a b c d
  · simpa only [h] using cell9 a b c d

theorem selection_values (t a c x : Nat) (cb : c≤1) (p : Selection t a c x) :
    (t=7 ∨ t=8) ∧ LateThird x := by
  unfold Selection at p
  unfold LateThird
  omega

theorem source_opposite (z A C E third fourth t a c x : Nat)
    (old : Terminal33SevenTwelveEightSmallFifth.Selection z A C E third fourth)
    (same : t=fourth) (future : Selection t a c x) : A+C=1 := by
  unfold Terminal33SevenTwelveEightSmallFifth.Selection at old
  unfold Selection at future
  omega

theorem late_zero_ports (u w x a b c h : Nat) (q42 q43 q44 q45 : List Nat)
    (p : Terminal41TripleFuture.Profile u w x a b c h q42 q43 q44 q45)
    (wzero : w=0) :
    c=0 ∧
    ((h=0 ∧ q43=[11,10,6] ∧ q44=[3,1,13] ∧ q45=[4,5]) ∨
     (h=1 ∧ q43=[11,10,7] ∧ q44=[3,1,15] ∧ q45=[4,7])) := by
  rcases p.2.2 with low | high | other
  · rcases low with ⟨_,cz,hz,_,q43,q44,q45⟩
    exact ⟨cz,Or.inl ⟨hz,q43,q44,q45⟩⟩
  · rcases high with ⟨_,cz,h1,_,q43,q44,q45⟩
    exact ⟨cz,Or.inr ⟨h1,q43,q44,q45⟩⟩
  · have wz : w=1 := other.2.1
    omega

#print axioms old_nine_ports
#print axioms cover_one_zero
#print axioms certificate
#print axioms selection_values
#print axioms source_opposite
#print axioms late_zero_ports
end W20ScalarT240.Terminal33SevenTwelveEightFiveFuture
