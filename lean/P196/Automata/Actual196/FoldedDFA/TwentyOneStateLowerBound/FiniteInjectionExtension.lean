import P196.Automata.Actual196.FoldedDFA.TwentyOneStateLowerBound.Relabeling

/-! Extend two finite lists of distinct states to inverse state permutations.
The proof uses successive transpositions. It performs no state enumeration,
trajectory calculation, or new prefix-distinction check. -/
namespace Agent104.DFASafety.DFARelabeling
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def swapState {N : Nat} (a b x : Fin N) : Fin N :=
  if x = a then b else if x = b then a else x

private theorem swap_left {N : Nat} (a b : Fin N) :
    swapState a b a = b := by
  simp [swapState]

private theorem swap_right {N : Nat} (a b : Fin N) :
    swapState a b b = a := by
  by_cases h : b = a
  · subst b
    simp [swapState]
  · simp [swapState, h]

private theorem swap_fixed {N : Nat} (a b x : Fin N)
    (ha : x ≠ a) (hb : x ≠ b) : swapState a b x = x := by
  simp [swapState, ha, hb]

private theorem swap_involution {N : Nat} (a b x : Fin N) :
    swapState a b (swapState a b x) = x := by
  by_cases ha : x = a
  · subst x
    rw [swap_left, swap_right]
  · by_cases hb : x = b
    · subst x
      rw [swap_right, swap_left]
    · have hf := swap_fixed a b x ha hb
      calc
        swapState a b (swapState a b x) = swapState a b x :=
          congrArg (swapState a b) hf
        _ = x := hf

/-- A correspondence between two finite injective state lists extends to
mutually inverse permutations of the complete original state type. -/
theorem finite_injections_extend {N : Nat} :
    ∀ (K : Nat) (f g : Fin K → Fin N),
      (∀ i j, f i = f j → i = j) →
      (∀ i j, g i = g j → i = j) →
      ∃ forward backward : Fin N → Fin N,
        (∀ x, backward (forward x) = x) ∧
        (∀ x, forward (backward x) = x) ∧
        (∀ i, forward (f i) = g i) := by
  intro K
  induction K with
  | zero =>
      intro f g hf hg
      refine ⟨(fun x => x), (fun x => x), ?_, ?_, ?_⟩
      · intro x
        rfl
      · intro x
        rfl
      · intro i
        exact Fin.elim0 i
  | succ K ih =>
      intro f g hf hg
      let lift : Fin K → Fin (K + 1) := fun i =>
        ⟨i.val, by have hi := i.isLt; omega⟩
      let last : Fin (K + 1) := ⟨K, by omega⟩
      have hf0 : ∀ i j : Fin K, f (lift i) = f (lift j) → i = j := by
        intro i j he
        apply Fin.ext
        exact congrArg (fun z : Fin (K + 1) => z.val) (hf _ _ he)
      have hg0 : ∀ i j : Fin K, g (lift i) = g (lift j) → i = j := by
        intro i j he
        apply Fin.ext
        exact congrArg (fun z : Fin (K + 1) => z.val) (hg _ _ he)
      obtain ⟨u, v, hu, hv, hmatch⟩ :=
        ih (fun i => f (lift i)) (fun i => g (lift i)) hf0 hg0
      let a := u (f last)
      let b := g last
      let nextForward : Fin N → Fin N := fun x => swapState a b (u x)
      let nextBackward : Fin N → Fin N := fun x => v (swapState a b x)
      refine ⟨nextForward, nextBackward, ?_, ?_, ?_⟩
      · intro x
        change v (swapState a b (swapState a b (u x))) = x
        rw [swap_involution]
        exact hu x
      · intro x
        change swapState a b (u (v (swapState a b x))) = x
        rw [hv]
        exact swap_involution a b x
      · intro i
        by_cases hi : i.val < K
        · let j : Fin K := ⟨i.val, hi⟩
          have hli : lift j = i := by
            apply Fin.ext
            rfl
          have hnot : i ≠ last := by
            intro he
            have heval := congrArg (fun z : Fin (K + 1) => z.val) he
            change i.val = K at heval
            omega
          have huold : u (f i) = g i := by
            rw [← hli]
            exact hmatch j
          have hna : g i ≠ a := by
            intro he
            have he' : u (f i) = u (f last) := huold.trans he
            have hfi : f i = f last := by
              calc
                f i = v (u (f i)) := (hu _).symm
                _ = v (u (f last)) := congrArg v he'
                _ = f last := hu _
            exact hnot (hf _ _ hfi)
          have hnb : g i ≠ b := by
            intro he
            exact hnot (hg _ _ he)
          change swapState a b (u (f i)) = g i
          rw [huold]
          exact swap_fixed a b (g i) hna hnb
        · have he : i = last := by
            apply Fin.ext
            have hib := i.isLt
            change i.val = K
            omega
          subst i
          change swapState a b a = b
          exact swap_left a b

#print axioms finite_injections_extend
end Agent104.DFASafety.DFARelabeling
