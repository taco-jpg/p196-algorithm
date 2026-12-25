import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
The original saved m6 two-column loop and nine-column exit, with arbitrary
even padding. Every column keeps all ten original Transition predicates,
their complete nextState equalities, and the same adjacent emissions.
The three seen-high coefficient conditions are retained: K>=10 and I>=10
at exit input3, and G>=10 at exit input8. These are coefficient conditions,
not high-port conditions.

This is a local-chain obstruction, not a complete accepted word or an orbit.
No initial carry state, physical row width, terminal centre, earlier
predecessor, or membership in the ordinary196 orbit is asserted.
All finite data below are copied from eleven already saved edges.
-/
namespace Direct196Overflow.AZeroSavedLoop
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private def natAt (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

private def savedPorts : List (List (List Nat)) :=
  [[[0,0,2],[1,1,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],[[0,0,7],[1,1,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],[[0,0,2],[1,1,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,1,1],[0,0,0]],[[0,1,8],[1,1,0],[0,0,0],[0,1,0],[0,1,0],[0,1,0],[0,0,7],[0,0,0],[1,1,5],[0,1,0]],[[0,1,0],[1,0,7],[0,1,0],[1,1,0],[1,0,0],[1,0,0],[0,0,0],[0,0,0],[1,1,5],[1,0,0]],[[1,0,6],[0,0,6],[1,1,0],[1,1,0],[0,0,0],[0,1,0],[0,0,4],[0,1,0],[1,1,0],[0,0,0]],[[0,0,2],[0,0,9],[1,1,0],[1,1,0],[0,0,0],[1,1,0],[0,0,5],[0,1,0],[1,1,0],[0,0,0]],[[0,0,4],[0,0,6],[1,1,0],[1,0,0],[0,1,0],[1,1,0],[0,0,4],[0,1,0],[1,1,0],[0,0,0]],[[0,0,3],[0,1,8],[1,0,0],[0,1,0],[1,0,0],[1,0,0],[0,0,5],[0,1,0],[1,1,0],[0,0,0]],[[0,0,8],[1,1,2],[1,0,0],[0,1,0],[1,0,0],[1,0,0],[0,0,9],[1,1,0],[1,1,0],[0,0,0]]]

private def savedInputs : List (List Nat) :=
  [[7,9,0,0,0,0,0,0,0,0,0],[2,9,0,0,0,0,0,0,0,0,0],[7,9,0,0,1,3,7,7,14,5,11],[9,17,8,17,15,10,0,7,14,10,0],[16,6,14,9,0,1,4,4,9,5,11],[2,9,15,12,6,12,5,9,9,0,0],[4,6,15,12,5,11,4,9,9,0,0],[3,7,13,7,16,12,5,9,9,0,0],[8,11,9,9,9,9,9,14,9,0,0]]

private def portsAt (k r : Nat) : List Nat :=
  (((savedPorts[k]?).getD [])[r]?).getD []

private def rowState (k r : Nat) : State :=
  let g := natAt [1,1,0,0,0,0,1,0,1,0] r
  let p := portsAt k r
  ⟨g, natAt p 0, natAt p 1,
    if g = 0 then -1 else Int.ofNat (natAt p 2), true⟩

private def savedInput (k r : Nat) : Nat :=
  natAt ((savedInputs[k]?).getD []) r

def initialSavedState : Nat → State := rowState 0

def finalSavedState : Nat → State := rowState 9

private def CoupledColumn (s t : Nat → State) (a : Nat → Nat) : Prop :=
  (∀ r : Fin 10, Transition (s r.val) (a r.val) (t r.val)) ∧
  (∀ r : Fin 10, emit (s r.val) (a r.val) (t r.val).high = a (r.val+1)) ∧
  (a 10 = 0 ∨ a 10 = 11)

private instance (s t : Nat → State) (a : Nat → Nat) :
    Decidable (CoupledColumn s t a) := by
  unfold CoupledColumn
  infer_instance

private theorem fixed_loop :
    ∀ b : Fin 2, CoupledColumn (rowState b.val)
      (rowState ((b.val+1)%2)) (savedInput b.val) := by
  decide +kernel

private theorem fixed_exit :
    ∀ j : Fin 9, CoupledColumn (rowState j.val)
      (rowState (j.val+1)) (savedInput j.val) := by
  decide +kernel

private def paddedState (n j : Nat) : Nat → State :=
  if j < 2*n then rowState (j%2) else rowState (j-2*n)

private def paddedInput (n j : Nat) : Nat → Nat :=
  if j < 2*n then savedInput (j%2) else savedInput (j-2*n)

private theorem padded_step (n j : Nat) (hj : j < 2*n+9) :
    CoupledColumn (paddedState n j) (paddedState n (j+1))
      (paddedInput n j) := by
  by_cases h : j < 2*n
  · by_cases hn : j+1 < 2*n
    · have hp : j%2 < 2 := Nat.mod_lt j (by decide)
      have hs : (j+1)%2 = (j%2+1)%2 := by omega
      simpa only [paddedState,paddedInput,h,hn,if_true,hs]
        using fixed_loop ⟨j%2,hp⟩
    · have he : j+1 = 2*n := by omega
      have hp : j%2 = 1 := by omega
      have hz : j+1-2*n = 0 := by omega
      simpa only [paddedState,paddedInput,h,hn,if_true,if_false,hp,hz,
        Nat.reduceAdd,Nat.reduceMod]
        using fixed_loop ⟨1,by decide⟩
  · have hn : ¬ j+1 < 2*n := by omega
    have hs : j+1-2*n = (j-2*n)+1 := by omega
    have hb : j-2*n < 9 := by omega
    simpa only [paddedState,paddedInput,h,hn,if_false,hs]
      using fixed_exit ⟨j-2*n,hb⟩

/-- Only the original local transitions and adjacent output equalities.
The same state function joins every pair of consecutive columns. -/
def LocalBinaryChain (N : Nat) : Prop :=
  ∃ (s : Nat → Nat → State) (a : Nat → Nat → Nat),
    s 0 = initialSavedState ∧ s N = finalSavedState ∧
    (∀ j, j < N → ∀ r, r < 10 →
      Transition (s j r) (a j r) (s (j+1) r)) ∧
    (∀ j, j < N → ∀ r, r < 10 →
      emit (s j r) (a j r) (s (j+1) r).high = a j (r+1)) ∧
    (∀ j, j < N → a j 10 = 0 ∨ a j 10 = 11) ∧
    (∃ j, j < N ∧ 10 ≤ a j 3 ∧ 10 ≤ a j 5) ∧
    (∃ j, j < N ∧ 10 ≤ a j 7)

/-- Repeat the two saved loop columns n times, then take the nine saved exit
columns. The conclusion has no physical-centre or ordinary-orbit premise. -/
theorem padded_original_binary_columns (n : Nat) :
    LocalBinaryChain (2*n+9) := by
  refine ⟨paddedState n,paddedInput n,?_,?_,?_,?_,?_,?_,?_⟩
  · by_cases h : 0 < 2*n
    · simp only [paddedState,h,if_true,Nat.zero_mod,initialSavedState]
    · simp only [paddedState,h,if_false,Nat.zero_sub,initialSavedState]
  · have h : ¬ 2*n+9 < 2*n := by omega
    have hs : 2*n+9-2*n = 9 := by omega
    simp only [paddedState,h,if_false,hs,finalSavedState]
  · intro j hj r hr
    exact (padded_step n j hj).1 ⟨r,hr⟩
  · intro j hj r hr
    exact (padded_step n j hj).2.1 ⟨r,hr⟩
  · intro j hj
    exact (padded_step n j hj).2.2
  · have h : ¬ 2*n+3 < 2*n := by omega
    have hs : 2*n+3-2*n = 3 := by omega
    have hp : paddedInput n (2*n+3) = savedInput 3 := by
      simp only [paddedInput,h,if_false,hs]
    refine ⟨2*n+3,by omega,?_,?_⟩
    · simpa only [hp] using (show 10 ≤ savedInput 3 3 by decide)
    · simpa only [hp] using (show 10 ≤ savedInput 3 5 by decide)
  · have h : ¬ 2*n+8 < 2*n := by omega
    have hs : 2*n+8-2*n = 8 := by omega
    have hp : paddedInput n (2*n+8) = savedInput 8 := by
      simp only [paddedInput,h,if_false,hs]
    refine ⟨2*n+8,by omega,?_⟩
    simpa only [hp] using (show 10 ≤ savedInput 8 7 by decide)

/-- No finite uniform lookahead bounds these local chains.
Additional physical history or centre information is therefore essential
for an exclusion using this relation. -/
theorem no_uniform_local_horizon :
    ¬ ∃ B : Nat, ∀ N : Nat, LocalBinaryChain N → N ≤ B := by
  intro h
  rcases h with ⟨B,hB⟩
  have hb := hB (2*B+9) (padded_original_binary_columns B)
  omega

#print axioms padded_original_binary_columns
#print axioms no_uniform_local_horizon
end Direct196Overflow.AZeroSavedLoop
