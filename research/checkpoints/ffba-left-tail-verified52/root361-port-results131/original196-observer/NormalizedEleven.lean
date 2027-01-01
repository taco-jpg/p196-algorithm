import P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA

/-! A concrete eleven-state factor for the original folded DFA.
It remembers the pair-prefix residue under r -> (10*r+a)%11, including
even-width words. The optional center is read only by the final predicate.
No Closed, Safe, seed-acceptance or CountEscape theorem is asserted.
The six fixed pair-list distinctions refine saved round051 collisions;
their arithmetic is checked by the kernel. Orbit membership is not reproved.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace P196.OriginalCountObserver.NormalizedEleven

open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def scan11 : Nat → List Nat → Nat
  | r, [] => r
  | r, a :: xs => scan11 ((10*r+a)%11) xs

def residue (xs : List Nat) : Nat := scan11 0 xs

def observer : DFA 11 where
  positive := by decide
  step r a := ⟨(10*r.val+a)%11, Nat.mod_lt _ (by decide)⟩
  final r center := match center with
    | none => true
    | some c => decide (c%11=(2*r.val)%11)

theorem run_value (r : Fin 11) (xs : List Nat) :
    (observer.run r xs).val = scan11 r.val xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    exact ih (observer.step r a)

theorem run_from_start (xs : List Nat) :
    (observer.run observer.start xs).val = residue xs := by
  exact run_value observer.start xs

theorem residue_lt (xs : List Nat) : residue xs < 11 := by
  rw [← run_from_start]
  exact (observer.run observer.start xs).isLt

theorem scan_append (r : Nat) (xs ys : List Nat) :
    scan11 r (xs++ys) = scan11 (scan11 r xs) ys := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih => exact ih ((10*r+a)%11)

theorem accepts_some_iff (xs : List Nat) (c : Nat) :
    observer.accepts ⟨xs, some c⟩ ↔ c%11=(2*residue xs)%11 := by
  change decide (c%11=(2*(observer.run observer.start xs).val)%11)=true ↔ _
  rw [run_from_start]
  simp

theorem accepts_none (xs : List Nat) : observer.accepts ⟨xs, none⟩ := by
  rfl

theorem run_ne_of_residue_ne (xs ys : List Nat)
    (h : residue xs ≠ residue ys) :
    observer.run observer.start xs ≠ observer.run observer.start ys := by
  intro he
  have hv := congrArg Fin.val he
  rw [run_from_start, run_from_start] at hv
  exact h hv

structure Sample where
  sourceIndex : Nat
  input : List Nat
  alias : List Nat
  center : Option Nat

def samples : List Sample := [
  ⟨5, [6,5,17,15,14,15,14,12,15,13,10,13,16,15,16,17], [2,14,9,5,4,3,16,0,16,10,6,12,8,18,9,0], some 16⟩,
  ⟨6, [4,5,6,13,16,15,15,9,0,17,11,8,10,12,12,8,5], [14,7,15,14,11,12,12,0,8,4,13,17,7,12,12,18,5], some 6⟩,
  ⟨88, [16,17,7,0,10,10,9,8,2,13,16,17,14,2,0,6,3,3,6,8,10,17,0], [15,11,10,2,14,8,13,0,9,4,17,2,0,10,13,13,6,1,18,6,5,10,14], some 6⟩,
  ⟨162, [4,5,5,5,8,12,13,9,3,6,12,10,12,5,14,14,15,9,8,14,14], [14,3,3,1,14,17,13,7,17,5,15,8,2,6,8,2,6,7,2,4,17], some 16⟩,
  ⟨193, [17,11,12,8,0,1,18,1,5,17,10,14,14,8], [3,0,3,2,12,5,3,1,16,1,7,15,13,0], some 12⟩,
  ⟨266, [8,16,14,8,11,16,10,9,7,6,14], [13,6,12,11,15,11,15,16,3,12,5], none⟩
]

/-- Exact finite diagnostics for these six saved same-count pairs only. -/
theorem samples_checked :
    samples.all (fun p =>
      decide (p.input.length=p.alias.length) &&
      decide (residue p.input ≠ residue p.alias)) = true := by
  decide +kernel

theorem samples_distinguished (p : Sample) (hp : p ∈ samples) :
    observer.run observer.start p.input ≠ observer.run observer.start p.alias := by
  apply run_ne_of_residue_ne
  have h := (List.all_eq_true.mp samples_checked) p hp
  exact of_decide_eq_true (Bool.and_eq_true.mp h).2

#print axioms run_value
#print axioms run_from_start
#print axioms residue_lt
#print axioms scan_append
#print axioms accepts_some_iff
#print axioms accepts_none
#print axioms run_ne_of_residue_ne
#print axioms samples_checked
#print axioms samples_distinguished

end P196.OriginalCountObserver.NormalizedEleven
