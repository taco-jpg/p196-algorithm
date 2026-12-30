import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal57TwoNineRange
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def EntryDomain (k x : Nat) : Prop :=
  (k=2 ∧ x∈[9,10,11,12,13,14,15,16,17]) ∨
  (k=9 ∧ x∈[11,12,13,14,15])

def row58 (k : Nat) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,k,x.val] a.val).take 3

def row59 (k : Nat) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 k x a) b.val).take 3

def row60 (k : Nat) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 k x a b) c.val).take 3

def row61 (k : Nat) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 k x a b c) d.val).take 2

/-- This first-edge identity suffices for the newly required second-nine range. -/
theorem nine_head_formula : ∀ (x : Fin 19) (a : Fin 2),
    (row58 9 x a).getD 0 0=16+(x.val+a.val)/10 := by
  decide +kernel

theorem nine_high_excluded (x : Fin 19) (a : Fin 2)
    (hx : 10≤x.val) (hh : (row58 9 x a).getD 0 0=16) : False := by
  have h := nine_head_formula x a
  omega

def Selected (k : Nat) (x : Fin 19) (a b c d : Fin 2) : Prop :=
  k=2 ∧ x.val=10 ∧ a.val=0 ∧ c.val=1 ∧
  row58 k x a=[16,5,0] ∧ row59 k x a b=[15,12,5] ∧
  row60 k x a b c=[11,5,12] ∧ row61 k x a b c d=[7,8]

private def TwoGate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  x.val∈[9,10,11,12,13,14,15,16,17] →
  (row58 2 x a).getD 0 0=16 →
  (row59 2 x a b).getD 0 0=15 →
  (row60 2 x a b c).getD 0 0=11 →
  (row61 2 x a b c d).getD 0 0=7 →
  (row61 2 x a b c d).getD 1 0∈[1,4,6,8] →
  Selected 2 x a b c d

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (TwoGate x a b c d) := by
  unfold TwoGate Selected
  infer_instance

private theorem two_checked : ∀ (x : Fin 19) (a b c d : Fin 2),
    TwoGate x a b c d := by
  decide +kernel

private theorem new_nine_lower (x : Nat)
    (h : x∈[11,12,13,14,15]) : 10≤x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

/-- Only the two new entry ranges are covered. The two unselected inlets remain free. -/
theorem certificate (k : Nat) (x : Fin 19) (a b c d : Fin 2)
    (hentry : EntryDomain k x.val)
    (h58 : (row58 k x a).getD 0 0=16)
    (h59 : (row59 k x a b).getD 0 0=15)
    (h60 : (row60 k x a b c).getD 0 0=11)
    (h61 : (row61 k x a b c d).getD 0 0=7)
    (hsecond : (row61 k x a b c d).getD 1 0∈[1,4,6,8]) :
    Selected k x a b c d := by
  rcases hentry with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  · exact two_checked x a b c d hx h58 h59 h60 h61 hsecond
  · exact False.elim (nine_high_excluded x a (new_nine_lower x.val hx) h58)

theorem selected_links (b d : Fin 2) :
    (10+0)/10=1 ∧ (0+b.val)/10=0 ∧
    (5+1)/10=0 ∧ (12+d.val)/10=1 := by
  have hb := b.isLt
  have hd := d.isLt
  omega

#print axioms nine_head_formula
#print axioms nine_high_excluded
#print axioms certificate
#print axioms selected_links
end W20ScalarT240.Terminal57TwoNineRange
