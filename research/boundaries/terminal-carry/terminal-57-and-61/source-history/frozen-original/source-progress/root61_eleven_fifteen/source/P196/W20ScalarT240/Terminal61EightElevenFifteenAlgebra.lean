import P196.W20ScalarT240.Terminal65ThirteenFourthPortsActual
import P196.W20ScalarT240.Terminal57FiveHighMiddleAlgebra

namespace W20ScalarT240.Terminal61EightElevenFifteen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (x : Nat) (a : Fin 2) : List Nat :=
  (step 61 [7,8,11,15,x] a.val).take 5
def row63 (x : Nat) (a b : Fin 2) : List Nat :=
  (step 62 (row62 x a) b.val).take 5
def row64 (x : Nat) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 x a b) c.val).take 5
def row65 (x : Nat) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 x a b c) d.val).take 4

def Result (x : Nat) (a b c d e : Fin 2) : Prop :=
  (x=7 ∧ a.val=1 ∧ c.val=1 ∧ row64 x a b c=[15,9,3,12,9] ∧
    ((d.val=0 ∧ e.val=1 ∧ row65 x a b c d=[5,13,6,2]) ∨
     (d.val=1 ∧ row65 x a b c d=[5,13,6,3]))) ∨
  (x=8 ∧ a.val=0 ∧ c.val=0 ∧ row64 x a b c=[15,9,3,12,0] ∧
    row65 x a b c d=[5,13,6,3]) ∨
  (x=8 ∧ a.val=0 ∧ c.val=1 ∧ e.val=0 ∧
    row64 x a b c=[15,9,3,12,1] ∧ row65 x a b c d=[5,13,6,4]) ∨
  (((x=10 ∧ a.val=0) ∨ (x=14 ∧ a.val=1)) ∧ c.val=1 ∧ d.val=0 ∧
    row64 x a b c=[15,9,3,13,9] ∧ row65 x a b c d=[5,13,7,3]) ∨
  (((x=11 ∧ a.val=0) ∨ (x=15 ∧ a.val=1)) ∧
    ((c.val=0 ∧ e.val=1 ∧ row64 x a b c=[15,9,3,13,12] ∧
        row65 x a b c d=[5,13,7,7]) ∨
     (c.val=1 ∧ e.val=0 ∧ row64 x a b c=[15,9,3,13,13] ∧
        row65 x a b c d=[5,13,7,8]))) ∨
  (x=14 ∧ a.val=0 ∧ c.val=0 ∧ e.val=0 ∧
    row64 x a b c=[15,9,3,13,4] ∧ row65 x a b c d=[5,13,7,8])

private def Gate (x : Fin 11) (a b c d e : Fin 2) : Prop :=
  Terminal65ThirteenFourthPorts.Port
    ((row65 (x.val+6) a b c d).getD 2 0)
    ((row65 (x.val+6) a b c d).getD 3 0) e.val →
    Result (x.val+6) a b c d e

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 11) (a b c d e : Fin 2) :
    Decidable (Gate x a b c d e) := by
  unfold Gate Result
  infer_instance

private theorem checked : ∀ x : Fin 11, ∀ a b c d e : Fin 2,
    Gate x a b c d e := by
  decide +kernel

theorem certificate (x : Nat) (lower : 6≤x) (upper : x≤16)
    (a b c d e : Fin 2)
    (port : Terminal65ThirteenFourthPorts.Port
      ((row65 x a b c d).getD 2 0) ((row65 x a b c d).getD 3 0) e.val) :
    Result x a b c d e := by
  let y : Fin 11 := ⟨x-6,by omega⟩
  have hy : y.val+6=x := by dsimp only [y]; omega
  have h := checked y a b c d e
  unfold Gate at h
  rw [hy] at h
  exact h port

theorem source60_fixed :
    Terminal57FiveHighMiddle.row60 (8 : Fin 19) (0 : Fin 2)=[11,14,3,17,16] := by
  decide +kernel

theorem incoming_interval : ∀ u : Fin 19, ∀ a : Fin 2,
    6≤((step 60 [11,14,3,17,16,u.val] a.val).take 5).getD 4 0 ∧
    ((step 60 [11,14,3,17,16,u.val] a.val).take 5).getD 4 0≤16 := by
  decide +kernel

theorem selected_values (x : Nat) (a b c d e : Fin 2) (h : Result x a b c d e) :
    x∈[7,8,10,11,14,15] ∧
    (((row65 x a b c d).getD 2 0=6 ∧
       (row65 x a b c d).getD 3 0∈[2,3,4]) ∨
     ((row65 x a b c d).getD 2 0=7 ∧
       (row65 x a b c d).getD 3 0∈[3,7,8])) := by
  simp only [Result] at h
  rcases h with h | h | h | h | h | h
  · rcases h with ⟨rfl,_,_,_,p | p⟩
    · simp [p.2.2]
    · simp [p.2]
  · rcases h with ⟨rfl,_,_,_,q⟩
    simp [q]
  · rcases h with ⟨rfl,_,_,_,_,q⟩
    simp [q]
  · rcases h with ⟨hx,_,_,_,q⟩
    rcases hx with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [q]
  · rcases h with ⟨hx,p | p⟩
    · rcases hx with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [p.2.2.2]
    · rcases hx with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [p.2.2.2]
  · rcases h with ⟨rfl,_,_,_,_,q⟩
    simp [q]

#print axioms certificate
#print axioms source60_fixed
#print axioms incoming_interval
#print axioms selected_values
end W20ScalarT240.Terminal61EightElevenFifteen
