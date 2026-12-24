import P196.Obstructions.UniformTargets.ExtremeRoots.Prefix

/-! Genuine time-closed TStep columns supply exactly the old all-base
predecessor trace. No trace or predecessor restriction is assumed. -/

namespace P196.PaperExtremeRoots

open MultiCounterJunction PaperAdjacentOnes PaperAdjacentCounts PaperExtremeIsolation

theorem map_takeFn {α β : Type} (f : α → β) (n : Nat) (g : Nat → α) :
    (takeFn n g).map f = takeFn n (fun t => f (g t)) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp only [takeFn, List.map_cons, ih]

theorem pointwise_trace (b L c Y n : Nat) (g : Nat → Bool)
    (tr : Nat → Triple) (x : Nat → Nat)
    (hx : ∀ t, t < n → (tr t).1 = x t)
    (ha : ∀ t, t < n → Admissible b L c Y (g t) (tr t))
    (hs : ∀ t, t < n → x (t + 1) = next b c (g t) (tr t)) :
    Trace b L c Y (takeFn n g) (takeFn n tr) (x 0) (x n) := by
  induction n generalizing g tr x with
  | zero => rfl
  | succ n ih =>
    change (tr 0).1 = x 0 ∧ Admissible b L c Y (g 0) (tr 0) ∧
      Trace b L c Y (takeFn n (fun t => g (t + 1)))
        (takeFn n (fun t => tr (t + 1))) (next b c (g 0) (tr 0)) (x (n + 1))
    refine ⟨hx 0 (by omega), ha 0 (by omega), ?_⟩
    rw [← hs 0 (by omega)]
    exact ih (fun t => g (t + 1)) (fun t => tr (t + 1)) (fun t => x (t + 1))
      (fun t ht => hx (t + 1) (by omega))
      (fun t ht => ha (t + 1) (by omega))
      (fun t ht => hs (t + 1) (by omega))

theorem column_data {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (i : Nat) (hi : i < width)
    (L c Y : Nat) (hcut : Cut p g L c Y (P.state (i + 1))) (t : Nat) (ht : t < p) :
    Admissible b L c Y (g t) (entry (g t) (P.coefficient i t) (P.state i t)) ∧
      P.coefficient i (t + 1) = next b c (g t) (entry (g t) (P.coefficient i t) (P.state i t)) ∧
      (P.state i t).h = (P.coefficient i t + c) / b := by
  have hbnd := state_bounds P hb i (by omega) t ht
  exact tstep_entry (P.steps i hi t ht) (P.bounded i hi t (by omega))
    hbnd.1 hbnd.2.2 (hcut t ht)

theorem column_trace {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (i : Nat) (hi : i < width)
    (L c Y : Nat) (hcut : Cut p g L c Y (P.state (i + 1))) :
    Trace b L c Y (takeFn p g)
      (takeFn p (fun t => entry (g t) (P.coefficient i t) (P.state i t)))
      (P.coefficient i 0) (P.coefficient i 0) := by
  have h := pointwise_trace b L c Y p g
    (fun t => entry (g t) (P.coefficient i t) (P.state i t)) (P.coefficient i)
    (fun _ _ => rfl) (fun t ht => (column_data P hb i hi L c Y hcut t ht).1)
    (fun t ht => (column_data P hb i hi L c Y hcut t ht).2.1)
  rwa [P.closed i hi] at h

/-- The actual input cut and every actual predecessor coefficient are forced
to zero by the previously verified all-base unique-predecessor theorem. -/
theorem zero_column_predecessor {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (i : Nat) (hi : i < width)
    (hcut : ZeroCut p g (P.state (i + 1))) :
    ZeroCut p g (P.state i) ∧ ∀ t, t < p → P.coefficient i t = 0 := by
  have he := unique_zero_predecessor b hb (takeFn p g)
    (takeFn p (fun t => entry (g t) (P.coefficient i t) (P.state i t)))
    (P.coefficient i 0) (column_trace P hb i hi 0 0 0 hcut)
  unfold zeroTrace at he
  rw [map_takeFn] at he
  have hc (t : Nat) (ht : t < p) : entry (g t) (P.coefficient i t) (P.state i t) = (0, 0, 0) := by
    have hv := congrArg (fun xs : List Triple => xs.getD t (0, 0, 0)) he
    dsimp only at hv
    rwa [takeFn_getD p _ _ t ht, takeFn_getD p _ _ t ht] at hv
  have hx (t : Nat) (ht : t < p) : P.coefficient i t = 0 := congrArg Prod.fst (hc t ht)
  refine ⟨?_, hx⟩
  intro t ht
  have hh := (column_data P hb i hi 0 0 0 hcut t ht).2.2
  rw [hx t ht, Nat.zero_add, Nat.zero_div] at hh
  refine ⟨congrArg (fun e : Triple => e.2.1) (hc t ht), hh, ?_⟩
  intro hg
  simpa only [entry, hg, if_true] using congrArg (fun e : Triple => e.2.2) (hc t ht)

theorem top_column_predecessor {b p width : Nat} {g : Nat → Bool}
    (P : PhysicalPrefix b p width g) (hb : 2 ≤ b) (i : Nat) (hi : i < width)
    (hcut : TopCut b p g (P.state (i + 1))) :
    TopCut b p g (P.state i) ∧ ∀ t, t < p → P.coefficient i t = 2 * b - 2 := by
  have he := unique_top_predecessor b hb (takeFn p g)
    (takeFn p (fun t => entry (g t) (P.coefficient i t) (P.state i t)))
    (P.coefficient i 0) (column_trace P hb i hi 1 1 (b - 1) hcut)
  unfold topTrace at he
  rw [map_takeFn] at he
  have hc (t : Nat) (ht : t < p) :
      entry (g t) (P.coefficient i t) (P.state i t) =
        (2 * b - 2, 1, if g t then b - 1 else 0) := by
    have hv := congrArg (fun xs : List Triple => xs.getD t (0, 0, 0)) he
    dsimp only at hv
    rwa [takeFn_getD p _ _ t ht, takeFn_getD p _ _ t ht] at hv
  have hx (t : Nat) (ht : t < p) : P.coefficient i t = 2 * b - 2 :=
    congrArg Prod.fst (hc t ht)
  refine ⟨?_, hx⟩
  intro t ht
  have hh := (column_data P hb i hi 1 1 (b - 1) hcut t ht).2.2
  rw [hx t ht] at hh
  have hd : (2 * b - 2 + 1) / b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hd] at hh
  refine ⟨congrArg (fun e : Triple => e.2.1) (hc t ht), hh, ?_⟩
  intro hg
  simpa only [entry, hg, if_true] using congrArg (fun e : Triple => e.2.2) (hc t ht)

#print axioms column_trace
#print axioms zero_column_predecessor
#print axioms top_column_predecessor

end P196.PaperExtremeRoots
