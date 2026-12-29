import P196.W20ScalarT240.Terminal56SixProfileAlgebra

namespace W20ScalarT240.Terminal56SixNext
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The four actual57..60 cut5 inlets and the actual61 cut4 inlet stay distinct. -/
def row58 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,9,7,3,z.val] a.val).take 5
def row59 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 z a) b.val).take 5
def row60 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 z a b) c.val).take 5
def row61 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 z a b c) d.val).take 4

private def Gate (z : Fin 19) (a b c d e : Fin 2) : Prop :=
  (z.val+a.val)/10=0 →
  (row61 z a b c d).take 3=[7,6,4] →
  ((row61 z a b c d).getD 3 0+e.val)/10=0 →
  0<z.val →
  z.val=5 ∧ a.val=0 ∧ c.val=0 ∧ e.val=0 ∧
    row61 z a b c d=[7,6,4,9]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate z a b c d e) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ z : Fin 19, ∀ a b c d e : Fin 2,
    Gate z a b c d e := by
  decide +kernel

theorem certificate (z : Fin 19) (a b c d e : Fin 2) :
    Gate z a b c d e := checked z a b c d e

/-- A separate four-edge61 transport, after its actual cut4 has become zero. -/
def later62 : List Nat := (step 61 [7,6,4,9] 0).take 4
def later63 (b : Fin 2) : List Nat := (step 62 later62 b.val).take 4
def later64 (b c : Fin 2) : List Nat := (step 63 (later63 b) c.val).take 4
def later65 (b c d : Fin 2) : List Nat := (step 64 (later64 b c) d.val).take 3

theorem later_certificate : ∀ b c d : Fin 2,
    later62=[15,12,8,18] ∧
    later63 b=[7,9,11,17] ∧
    later64 b c=[15,9,3,15+c.val] ∧
    later65 b c d=[5,13,9+c.val] := by
  decide +kernel

theorem later_third_zero (c : Nat) (hc : c≤1)
    (hs : Terminal65Third.ThirdValues 13 (9+c)) : c=0 := by
  have choices : c=0 ∨ c=1 := by omega
  rcases choices with rfl | rfl
  · rfl
  · simp [Terminal65Third.ThirdValues] at hs

private theorem incoming_checked : ∀ i j : Fin 2, ∀ z : Fin 19, ∀ g : Fin 2,
    0<((step 56 [14,12,6,1+9*i.val,2+9*j.val,z.val] g.val).take 5).getD 4 0 := by
  decide +kernel

/-- This concerns one new sixth coefficient, not the accepted fifth classifier. -/
theorem incoming_positive (w x : Nat) (z : Fin 19) (g : Fin 2)
    (hw : w=1 ∨ w=10) (hx : x=2 ∨ x=11) :
    0<((step 56 [14,12,6,w,x,z.val] g.val).take 5).getD 4 0 := by
  rcases hw with rfl | rfl <;> rcases hx with rfl | rfl
  · exact incoming_checked 0 0 z g
  · exact incoming_checked 0 1 z g
  · exact incoming_checked 1 0 z g
  · exact incoming_checked 1 1 z g

theorem bad_source (w x d a : Nat) (q : List Nat)
    (hs : Terminal56SixProfile.FifthProfile w x d a q) (hx : x=2 ∨ x=11) :
    a=0 ∧ q=[8,9,7,3] := by
  have h := hs.2
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals simp_all

theorem future_three (y a s t c v h : Nat)
    (hs : Terminal56SixProfile.FuturePort y a s t c v h) (hy : y=3) :
    a=0 ∧ s=6 ∧ t=4 ∧ c=0 ∧ v=13 ∧ h=0 := by
  simp only [Terminal56SixProfile.FuturePort,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all

theorem refined_values (x : Nat) (hs : x∈[2,3,6,7,11,12,15,16])
    (hn : ¬(x=2 ∨ x=11)) : x∈[3,6,7,12,15,16] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs ⊢
  omega

#print axioms certificate
#print axioms later_certificate
#print axioms later_third_zero
#print axioms incoming_positive
#print axioms bad_source
#print axioms future_three
#print axioms refined_values
end W20ScalarT240.Terminal56SixNext
