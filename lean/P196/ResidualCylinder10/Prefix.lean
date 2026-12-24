import P196.UniformCapGluing.SixChecker

/-! Deterministic extraction from complete actual right-cap acceptance.
No transition or physical-border test is removed from the executable prefix. -/
namespace P196ResidualCylinder10
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def capFrame (t : Nat) : CapFrame :=
  rightFrame (tableFrame (t%76)) (sixCarry 0 t) (sixDigit 0 t)
    (sixValue 0 ((t+1)%228))

def capStep (t : Nat) (Q Z : List Nat) : Prop :=
  let u := sixValue 0 t
  let v := sixValue 0 ((t+1)%228)
  Accept (capFrame t) ([u,u]++Q) ([v,v]++Z)

def capStepB (t : Nat) (Q Z : List Nat) : Bool :=
  let u := sixValue 0 t
  let v := sixValue 0 ((t+1)%228)
  acceptB (capFrame t) ([u,u]++Q) ([v,v]++Z)

theorem capStepB_iff (t : Nat) (Q Z : List Nat) :
    capStepB t Q Z=true ↔ capStep t Q Z :=
  acceptB_iff _ _ _

def extractNext (width t : Nat) (Q : List Nat) : List Nat :=
  let f := capFrame t
  let u := sixValue 0 t
  ((frameWindow f ([u,u]++Q)).drop (f.targetLeft.length+2)).take width

/-- Full-window equality and the actual successor width determine the
entire successor cap uniquely, including its relation to both target borders. -/
theorem extractNext_of_accept (width t : Nat) (Q Z : List Nat)
    (hwidth : Z.length=width) (h : capStep t Q Z) : extractNext width t Q=Z := by
  have he := h.2.2.1
  unfold extractNext
  dsimp only at he ⊢
  rw [he,List.append_assoc,List.drop_append]
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  exact List.take_left' hwidth

/-- A finite run checks the complete reflected Accept predicate at each
step before continuing with the uniquely extracted fixed-width successor. -/
def follows (width start n : Nat) (Q : List Nat) : Bool :=
  match n with
  | 0 => true
  | k+1 =>
    let Z := extractNext width start Q
    capStepB start Q Z && follows width (start+1) k Z
termination_by structural n

/-- Every actual fixed-width prefix passes the deterministic full checker.
This bridge is the reason a finite rejection excludes all possible successors. -/
theorem follows_of_prefix (width start n : Nat) (Q : Nat → List Nat)
    (hwidth : ∀ i, i≤n → (Q i).length=width)
    (hsteps : ∀ i, i<n → capStep (start+i) (Q i) (Q (i+1))) :
    follows width start n (Q 0)=true := by
  induction n generalizing start Q with
  | zero => rfl
  | succ n ih =>
    have hs : capStep start (Q 0) (Q 1) := by simpa using hsteps 0 (by omega)
    have he := extractNext_of_accept width start (Q 0) (Q 1) (hwidth 1 (by omega)) hs
    have ht : follows width (start+1) n (Q 1)=true := by
      apply ih (start+1) (fun i => Q (i+1))
      · intro i hi
        exact hwidth (i+1) (by omega)
      · intro i hi
        have hp : (start+1)+i=start+(i+1) := by omega
        simpa only [hp] using hsteps (i+1) (by omega)
    simp only [follows,he,Bool.and_eq_true]
    exact ⟨(capStepB_iff _ _ _).mpr hs,ht⟩

#print axioms capStepB_iff
#print axioms extractNext_of_accept
#print axioms follows_of_prefix
end P196ResidualCylinder10
