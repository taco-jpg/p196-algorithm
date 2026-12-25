import P196.Direct196Overflow.AZeroHighIResetSevenContinuation

/-!
A fixed symbolic control for the remaining SevenRetained local relation.
Six original P..E columns reach a two-column loop. The same state tuple
joins every column, including the exceptional coefficient9 carries.

This is an infinite local chain, not a collection of complete physical
rows. No R transition, original initial carry, row width, reflection,
terminal centre, predecessor history, or ordinary196 membership is asserted.
The finite literals were derived directly from the displayed carry equations;
no outgoing-row, inverse, rank, trajectory, or centre query is used.
-/
namespace Direct196Overflow.AZeroSevenRetainedLocalLoop
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroHighIResetSevenContinuation
set_option autoImplicit false
set_option Elab.async false

private def natAt (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

/-- Rows P,L,K,J,I,H,G,F,E. Each entry is low, high, delay-toNat. -/
private def fixedPorts : List (List (List Nat)) :=
  [
    [[0,0,7],[1,1,0],[0,0,0],[1,1,0],[1,1,0],[1,1,0],[0,0,0],[1,0,4],[1,0,0]],
    [[0,0,6],[1,1,0],[0,0,0],[1,1,0],[1,0,0],[1,1,0],[0,0,0],[0,0,0],[0,0,0]],
    [[0,0,6],[1,0,0],[0,1,0],[1,1,0],[0,0,0],[1,1,0],[0,0,0],[0,0,0],[0,0,0]],
    [[0,0,1],[0,0,0],[1,1,0],[1,1,0],[0,1,0],[1,1,0],[0,0,0],[0,0,0],[0,0,0]],
    [[0,0,7],[0,0,0],[1,1,0],[1,0,0],[0,1,0],[1,1,0],[0,0,0],[0,0,0],[0,0,0]],
    [[0,0,0],[0,0,0],[1,0,0],[1,0,0],[0,1,0],[1,1,0],[0,0,0],[0,0,0],[0,0,0]],
    [[0,0,4],[0,1,0],[1,0,0],[1,0,0],[0,1,0],[1,1,0],[0,0,0],[0,0,0],[0,0,0]],
    [[0,0,5],[0,1,0],[1,0,0],[1,0,0],[0,1,0],[1,1,0],[0,0,0],[0,0,0],[0,0,0]]
  ]

/-- Complete adjacent P..D input tuples for the six entry and two loop columns. -/
private def fixedInputs : List (List Nat) :=
  [
    [6,13,8,16,14,9,0,0,5,11],
    [6,12,5,11,4,9,0,0,0,0],
    [1,7,15,11,4,9,0,0,0,0],
    [7,8,16,14,9,9,0,0,0,0],
    [0,7,14,9,9,9,0,0,0,0],
    [4,4,9,9,9,9,0,0,0,0],
    [5,9,9,9,9,9,0,0,0,0],
    [4,9,9,9,9,9,0,0,0,0]
  ]

private def rowState (k r : Nat) : State :=
  let g := natAt [1,0,0,0,0,1,0,1,0] (r-1)
  let p := (((fixedPorts[k]?).getD [])[r-1]?).getD []
  ⟨g, natAt p 0, natAt p 1,
    if g = 0 then -1 else Int.ofNat (natAt p 2), true⟩

private def rowInput (k r : Nat) : Nat :=
  natAt ((fixedInputs[k]?).getD []) (r-1)

private def CoupledColumn (s t : Nat → State) (a : Nat → Nat) : Prop :=
  (∀ r : Fin 9, Transition (s (r.val+1)) (a (r.val+1)) (t (r.val+1))) ∧
  (∀ r : Fin 9, emit (s (r.val+1)) (a (r.val+1))
    (t (r.val+1)).high = a ((r.val+1)+1)) ∧
  (a 10 = 0 ∨ a 10 = 11)

private instance (s t : Nat → State) (a : Nat → Nat) :
    Decidable (CoupledColumn s t a) := by
  unfold CoupledColumn
  infer_instance

private theorem fixed_initial : SevenRetained (rowState 0) := by
  unfold SevenRetained
  decide +kernel

private theorem fixed_entry :
    ∀ j : Fin 6, CoupledColumn (rowState j.val)
      (rowState (j.val+1)) (rowInput j.val) := by
  decide +kernel

private theorem fixed_loop :
    ∀ b : Fin 2, CoupledColumn (rowState (6+b.val))
      (rowState (6+(b.val+1)%2)) (rowInput (6+b.val)) := by
  decide +kernel

private def continuedState (j : Nat) : Nat → State :=
  if j < 6 then rowState j else rowState (6+(j-6)%2)

private def continuedInput (j : Nat) : Nat → Nat :=
  if j < 6 then rowInput j else rowInput (6+(j-6)%2)

private theorem continued_step (j : Nat) :
    CoupledColumn (continuedState j) (continuedState (j+1))
      (continuedInput j) := by
  by_cases h : j < 6
  · by_cases hn : j+1 < 6
    · simpa only [continuedState,continuedInput,h,hn,if_true]
        using fixed_entry ⟨j,h⟩
    · have he : j+1 = 6 := by omega
      have hz : 6+(j+1-6)%2 = j+1 := by omega
      simpa only [continuedState,continuedInput,h,hn,if_true,if_false,hz]
        using fixed_entry ⟨j,h⟩
  · have hn : ¬ j+1 < 6 := by omega
    have hb : (j-6)%2 < 2 := Nat.mod_lt (j-6) (by decide)
    have hs : (j+1-6)%2 = ((j-6)%2+1)%2 := by omega
    simpa only [continuedState,continuedInput,h,hn,if_false,hs]
      using fixed_loop ⟨(j-6)%2,hb⟩

/-- The exact local SevenRetained relation has an infinite, eventually
two-periodic binary continuation. Complete-row and history obligations are
not part of this existential local control. -/
theorem seven_retained_has_periodic_local_binary_continuation :
    ∃ (s : Nat → Nat → State) (a : Nat → Nat → Nat),
    SevenRetained (s 0) ∧
    (∀ j r, 1 ≤ r → r < 10 →
      Transition (s j r) (a j r) (s (j+1) r)) ∧
    (∀ j r, 1 ≤ r → r < 10 →
      emit (s j r) (a j r) (s (j+1) r).high = a j (r+1)) ∧
    (∀ j, a j 10 = 0 ∨ a j 10 = 11) ∧
    (∀ j, 6 ≤ j → s (j+2) = s j ∧ a (j+2) = a j) := by
  refine ⟨continuedState,continuedInput,fixed_initial,?_,?_,?_,?_⟩
  · intro j r hr1 hr10
    have hri : r-1+1 = r := by omega
    simpa only [hri] using (continued_step j).1 ⟨r-1,by omega⟩
  · intro j r hr1 hr10
    have hri : r-1+1 = r := by omega
    simpa only [hri] using (continued_step j).2.1 ⟨r-1,by omega⟩
  · intro j
    exact (continued_step j).2.2
  · intro j hj
    have h : ¬ j < 6 := by omega
    have hn : ¬ j+2 < 6 := by omega
    have hm : (j+2-6)%2 = (j-6)%2 := by omega
    constructor
    · simp only [continuedState,h,hn,if_false,hm]
    · simp only [continuedInput,h,hn,if_false,hm]

#print axioms seven_retained_has_periodic_local_binary_continuation
end Direct196Overflow.AZeroSevenRetainedLocalLoop
