import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParity0001

universe u

/-!
A two-state coordinate separating the four saved batch31 alias pairs.
The base transition is a parameter. Canonical Core.DFA binding and a numeric
search adapter are separate pending tasks. No physical-step certificate is
copied or evaluated, and no invariant-existence result is asserted.
-/

def count8 : List Nat → Nat
  | [] => 0
  | symbol :: rest => (if symbol = 8 then 1 else 0) + count8 rest

def advance (r : Fin 2) (symbol : Nat) : Fin 2 :=
  ⟨(r.val + (if symbol = 8 then 1 else 0)) % 2,
    Nat.mod_lt _ (by decide)⟩

def step {α : Type u} (delta : α → Nat → α)
    (state : α × Fin 2) (symbol : Nat) : α × Fin 2 :=
  (delta state.1 symbol, advance state.2 symbol)

def run {α : Type u} (delta : α → Nat → α)
    (state : α × Fin 2) (xs : List Nat) : α × Fin 2 :=
  xs.foldl (step delta) state

theorem project_run {α : Type u} (delta : α → Nat → α)
    (q : α) (r : Fin 2) (xs : List Nat) :
    (run delta (q, r) xs).1 = xs.foldl delta q := by
  induction xs generalizing q r with
  | nil => rfl
  | cons symbol rest ih =>
      change (run delta (delta q symbol, advance r symbol) rest).1 =
        rest.foldl delta (delta q symbol)
      exact ih (delta q symbol) (advance r symbol)

theorem register_run {α : Type u} (delta : α → Nat → α)
    (q : α) (r : Fin 2) (xs : List Nat) :
    (run delta (q, r) xs).2.val = (r.val + count8 xs) % 2 := by
  induction xs generalizing q r with
  | nil =>
      change r.val = (r.val + 0) % 2
      exact (Nat.mod_eq_of_lt r.isLt).symm
  | cons symbol rest ih =>
      have h := ih (delta q symbol) (advance r symbol)
      calc
        (run delta (q, r) (symbol :: rest)).2.val =
            ((r.val + (if symbol = 8 then 1 else 0)) % 2 +
              count8 rest) % 2 := h
        _ = (r.val + count8 (symbol :: rest)) % 2 := by
          simp only [count8]
          omega

private theorem register_from_zero {α : Type u}
    (delta : α → Nat → α) (q : α) (xs : List Nat) :
    (run delta (q, (0 : Fin 2)) xs).2.val = count8 xs % 2 := by
  have h := register_run delta q (0 : Fin 2) xs
  change (run delta (q, (0 : Fin 2)) xs).2.val =
    (0 + count8 xs) % 2 at h
  simpa only [Nat.zero_add] using h

private theorem parity_runs_ne {α : Type u}
    (delta : α → Nat → α) (q : α) (xs ys : List Nat)
    (hne : count8 xs % 2 ≠ count8 ys % 2) :
    run delta (q, (0 : Fin 2)) xs ≠
      run delta (q, (0 : Fin 2)) ys := by
  intro he
  have hclock := congrArg (fun s : α × Fin 2 => s.2.val) he
  exact hne ((register_from_zero delta q xs).symm.trans
    (hclock.trans (register_from_zero delta q ys)))

/-- Accepted-side pair lists in saved witness order 106,120,133,138. -/
def acceptedPairs (i : Fin 4) : List Nat :=
  match i.val with
  | 0 => [4,6,17,14,3,14,14,10,17,9,5,14,3,4,2,14,16,14,7,14,9,4,17,18,16,6]
  | 1 => [17,4,18,2,17,8,6,15,9,3,17,8,7,6,7,16,17,5,16,14,14,10,4,1,15,8,9,6,16]
  | 2 => [8,8,3,4,7,6,7,11,9,9,5,7,8,7,14,10,8,11,4,0,7,7,0,5,8,8,14,14,6,3,10,16,16]
  | _ => [12,11,16,9,18,11,16,16,6,8,6,0,4,6,1,13,10,12,15,6,5,6,4,9,0,9,9,17,17,9,4,6,1,9]

/-- Incoming-side pair lists in the same saved witness order. -/
def incomingPairs (i : Fin 4) : List Nat :=
  match i.val with
  | 0 => [4,6,12,4,8,9,6,6,17,9,5,14,3,4,2,14,16,14,7,14,9,4,17,18,16,6]
  | 1 => [17,4,11,1,9,6,3,9,17,8,3,15,5,13,2,0,9,5,16,14,14,10,4,1,15,8,9,6,16]
  | 2 => [8,8,3,4,7,6,7,11,9,9,5,7,8,7,14,10,8,11,4,0,7,7,0,5,8,8,14,14,6,6,9,4,8]
  | _ => [12,11,17,9]

/-- Common centers; Some 0 is distinct from None. -/
def aliasCenter (i : Fin 4) : Option Nat :=
  match i.val with
  | 0 => some 0
  | 1 => some 12
  | _ => none

/-- Four new small parity checks, with no physical predicate. -/
theorem four_parities_checked :
    ∀ i : Fin 4, count8 (acceptedPairs i) % 2 ≠
      count8 (incomingPairs i) % 2 := by
  decide

theorem four_aliases_separated {α : Type u}
    (delta : α → Nat → α) (q : α) (i : Fin 4) :
    run delta (q, (0 : Fin 2)) (acceptedPairs i) ≠
      run delta (q, (0 : Fin 2)) (incomingPairs i) := by
  exact parity_runs_ne delta q (acceptedPairs i) (incomingPairs i)
    (four_parities_checked i)

#print axioms project_run
#print axioms register_run
#print axioms four_parities_checked
#print axioms four_aliases_separated

end Agent104.DFASafety.NativeRefinements.Batch31SymbolEightParity0001
