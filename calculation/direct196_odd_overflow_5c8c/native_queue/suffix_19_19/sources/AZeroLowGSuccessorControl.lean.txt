import P196.Direct196Overflow.AZeroLowGSmallDelay

/-!
A fixed two-column control for the high-H LowG family.
The first I input9 uses the original low1 wrap, so the G4 branch does
not force the previously proposed successor J00/I00 ports.
The same next P has high0 while the second P input is9.
The root starts at growing ports(low0,high0,delay3), one of the six
specified saved root families. No complete word, centre, saved-prefix
reachability, or ordinary-orbit occurrence is asserted.
-/
namespace Direct196Overflow.AZeroLowGSuccessorControl
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSmallDelay
set_option autoImplicit false
set_option Elab.async false

def Port (s : State) (g l h d : Nat) : Prop :=
  s.overflow = g ∧ s.low = l ∧ s.high = h ∧ s.delay.toNat = d

/-- The exact final tuple of the two fixed original columns. -/
def EndPorts (s : Nat → State) : Prop :=
  Port (s 0) 1 0 0 4 ∧ Port (s 1) 1 0 0 9 ∧
  Port (s 2) 0 1 1 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 1 0 0 ∧ Port (s 5) 0 0 0 0 ∧
  Port (s 6) 1 1 0 3 ∧ Port (s 7) 0 0 1 0 ∧
  Port (s 8) 1 1 1 0 ∧ Port (s 9) 0 0 0 0

instance (s : Nat → State) : Decidable (EndPorts s) := by
  unfold EndPorts Port
  infer_instance

private def natAt (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

/-- Full original row order R,P,L,K,J,I,H,G,F,E. -/
private def fixedPorts : List (List (List Nat)) :=
  [
    [[0,0,3],[1,0,1],[0,1,0],[1,0,0],[0,0,0],
      [1,0,0],[1,1,4],[1,0,0],[1,1,0],[0,0,0]],
    [[0,0,5],[0,0,8],[1,1,0],[0,1,0],[0,1,0],
      [1,0,0],[1,1,0],[0,0,0],[1,1,0],[0,0,0]],
    [[0,0,4],[0,0,9],[1,1,0],[1,1,0],[1,0,0],
      [0,0,0],[1,0,3],[0,1,0],[1,1,0],[0,0,0]]
  ]

private def fixedInputs : List (List Nat) :=
  [[5,8,10,1,4,9,9,4,9,0,0],
   [4,9,17,16,13,6,13,4,9,0,0]]

private def fixedState (k r : Nat) : State :=
  let g := natAt [1,1,0,0,0,0,1,0,1,0] r
  let p := (((fixedPorts[k]?).getD [])[r]?).getD []
  ⟨g,natAt p 0,natAt p 1,
    if g = 0 then -1 else Int.ofNat (natAt p 2),true⟩

private def fixedInput (k r : Nat) : Nat :=
  natAt ((fixedInputs[k]?).getD []) r

private def FixedColumn (k : Nat) : Prop :=
  (∀ r : Fin 10, Transition (fixedState k r.val)
    (fixedInput k r.val) (fixedState (k+1) r.val)) ∧
  (∀ r : Fin 10, emit (fixedState k r.val) (fixedInput k r.val)
    (fixedState (k+1) r.val).high = fixedInput k (r.val+1)) ∧
  fixedInput k 10 = 0

private instance (k : Nat) : Decidable (FixedColumn k) := by
  unfold FixedColumn
  infer_instance

private theorem fixed_columns : ∀ k : Fin 2, FixedColumn k.val := by
  decide +kernel

/-- The large second P input alone, even with the stated root family,
does not force the shared successor P high port to1. Both complete
original columns and the first wrapped I9/G4 inputs are retained. -/
theorem large_second_P_low_high_witness :
    ∃ (s t u : Nat → State) (a b : Nat → Nat),
      ((s 0).overflow = 1 ∧ (s 0).low = 0 ∧
        (s 0).high = 0 ∧ (s 0).delay.toNat = 3) ∧
      LowGFamily (fun r => s (r+1)) 1 ∧ EndPorts u ∧
      (∀ r, r < 10 → Transition (s r) (a r) (t r)) ∧
      (∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1)) ∧
      (∀ r, r < 10 → Transition (t r) (b r) (u r)) ∧
      (∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1)) ∧
      (t 1).high = 0 ∧ b 1 = 9 ∧ a 5 = 9 ∧ a 7 = 4 ∧
      a 10 = 0 ∧ b 10 = 0 := by
  refine ⟨fixedState 0,fixedState 1,fixedState 2,
    fixedInput 0,fixedInput 1,by decide,by decide,by decide,?_,?_,?_,?_,
    by decide,by decide,by decide,by decide,?_,?_⟩
  · intro r hr
    exact (fixed_columns ⟨0,by decide⟩).1 ⟨r,hr⟩
  · intro r hr
    exact (fixed_columns ⟨0,by decide⟩).2.1 ⟨r,hr⟩
  · intro r hr
    exact (fixed_columns ⟨1,by decide⟩).1 ⟨r,hr⟩
  · intro r hr
    exact (fixed_columns ⟨1,by decide⟩).2.1 ⟨r,hr⟩
  · exact (fixed_columns ⟨0,by decide⟩).2.2
  · exact (fixed_columns ⟨1,by decide⟩).2.2

#print axioms large_second_P_low_high_witness
end Direct196Overflow.AZeroLowGSuccessorControl
