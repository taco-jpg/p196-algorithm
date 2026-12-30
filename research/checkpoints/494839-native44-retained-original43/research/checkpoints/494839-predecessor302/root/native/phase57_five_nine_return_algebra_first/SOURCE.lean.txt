import P196.W20ScalarT240.Terminal57FiveHighFifthAlgebra

namespace W20ScalarT240.Terminal57FiveNineReturn
open Terminal57FiveHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Profile (v c : Nat) (q59 q60 q61 : List Nat) : Prop :=
  v∈[1,2,3,4] ∧ q59=[15,16,11,4,v] ∧
  q60=[11,14,3,9,2*v+c] ∧ q61=[7,8,12,9+2*v+c]

def SourceSelection (w x a b c r : Nat) : Prop :=
  (w=11 ∧ ((x=0 ∧ a=0) ∨ (x=4 ∧ a=1)) ∧ r=15+c) ∨
  (w=15 ∧ ((x=9 ∧ a=1 ∧ c=1 ∧ r=14) ∨
    (((x=10 ∧ a=0) ∨ (x=14 ∧ a=1)) ∧ r=15+c) ∨
    (x=14 ∧ a=0 ∧ c=b ∧ r=11+3*b)))

private def Gate (w A : Nat) (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=A →
  ((row59 w x a b).getD 4 0+c.val)/10=0 →
  ((row60 w x a b c).getD 4 0+d.val)/10=0 →
  Profile ((row59 w x a b).getD 4 0) c.val
    (row59 w x a b) (row60 w x a b c) (row61 w x a b c d) ∧
  ((row61 w x a b c d).getD 3 0∈[0,1,2,5,6,10,11,14,15,16] →
    SourceSelection w x.val a.val b.val c.val ((row61 w x a b c d).getD 3 0))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (w A : Nat) (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate w A x a b c d) := by
  unfold Gate Profile SourceSelection
  infer_instance

private theorem eleven_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 11 0 x a b c d := by
  decide +kernel

private theorem fifteen_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 15 1 x a b c d := by
  decide +kernel

/-- New surviving source arms reuse the accepted fifth-row functions.
The later fourth cover is an explicit implication premise. -/
theorem certificate (w : Nat) (x : Fin 19) (a b c d : Fin 2)
    (entry : (w=11 ∧ (x.val+a.val)/10=0) ∨
      (w=15 ∧ (x.val+a.val)/10=1))
    (middle : ((row59 w x a b).getD 4 0+c.val)/10=0)
    (last : ((row60 w x a b c).getD 4 0+d.val)/10=0) :
    Profile ((row59 w x a b).getD 4 0) c.val
      (row59 w x a b) (row60 w x a b c) (row61 w x a b c d) ∧
    ((row61 w x a b c d).getD 3 0∈[0,1,2,5,6,10,11,14,15,16] →
      SourceSelection w x.val a.val b.val c.val ((row61 w x a b c d).getD 3 0)) := by
  rcases entry with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact eleven_gate x a b c d h middle last
  · exact fifteen_gate x a b c d h middle last

theorem fourth_lower (v c : Nat) (q59 q60 q61 : List Nat)
    (p : Profile v c q59 q60 q61) : 11≤q61.getD 3 0 := by
  obtain ⟨hv,_h59,_h60,h61⟩ := p
  rw [h61]
  change 11≤9+2*v+c
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  omega

theorem source_pairs (w x a b c r : Nat) (h : SourceSelection w x a b c r) :
    (w,x,a)∈[(11,0,0),(11,4,1),(15,9,1),(15,10,0),(15,14,0),(15,14,1)] := by
  simp only [SourceSelection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
  omega

#print axioms certificate
#print axioms fourth_lower
#print axioms source_pairs
end W20ScalarT240.Terminal57FiveNineReturn
