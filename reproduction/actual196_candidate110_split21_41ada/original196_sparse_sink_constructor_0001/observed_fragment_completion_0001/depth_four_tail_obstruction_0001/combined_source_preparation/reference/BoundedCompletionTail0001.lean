import P196.FoldedDFAMonitor.SparseSafetySink0001

/-!
# Bounded completion tails and equal-length aliases

Every hypothesis below is an explicit obligation. No particular transition
table, rank table, filter computation, or Horn provenance is certified here.
The length coordinate is arbitrary; it need not be parity or a residue.
Only legal folded pair symbols 0 through 18 are used; total-step defaults
outside that alphabet need not satisfy the rank or reconstruction hypotheses.
-/

namespace Agent104.DFASafety.BoundedCompletionTail0001

open Agent107.FoldedDFA

/-- Legal folded pair words; no assumption is made about other Nat symbols. -/
def LegalPairWord (xs : List Nat) : Prop :=
  ∀ q : Nat, q ∈ xs → q ≤ 18

/-- The base coordinate of a finite completion. Other coordinates may continue
to change after the base coordinate reaches its absorbing bottom. -/
structure BoundedDepthCoordinate {N : Nat} (M : DFA N) (B depth : Nat) where
  base : Fin N → Fin B
  bottom : Fin B
  rank : Fin B → Nat
  bottom_step : ∀ (a : Fin N) (q : Nat),
    q ≤ 18 → base a = bottom → base (M.step a q) = bottom
  rank_bounded : ∀ b : Fin B, b ≠ bottom → rank b ≤ depth
  step_rank : ∀ (a : Fin N) (q : Nat),
    q ≤ 18 → base a ≠ bottom → base (M.step a q) ≠ bottom →
      rank (base (M.step a q)) = rank (base a) + 1

private theorem base_bottom_run {N B depth : Nat} (M : DFA N)
    (C : BoundedDepthCoordinate M B depth) (xs : List Nat) :
    ∀ a : Fin N, LegalPairWord xs → C.base a = C.bottom →
      C.base (M.run a xs) = C.bottom := by
  induction xs with
  | nil =>
      intro a _ ha
      exact ha
  | cons q qs ih =>
      intro a hlegal ha
      have hq : q ≤ 18 := hlegal q (by simp)
      have hqs : LegalPairWord qs := by
        intro r hr
        exact hlegal r (by simp [hr])
      change C.base (M.run (M.step a q) qs) = C.bottom
      exact ih (M.step a q) hqs (C.bottom_step a q hq ha)

private theorem base_rank_of_run_nonbottom {N B depth : Nat} (M : DFA N)
    (C : BoundedDepthCoordinate M B depth) (xs : List Nat) :
    ∀ a : Fin N, LegalPairWord xs → C.base (M.run a xs) ≠ C.bottom →
      C.rank (C.base (M.run a xs)) = C.rank (C.base a) + xs.length := by
  induction xs with
  | nil =>
      intro a _ _
      rfl
  | cons q qs ih =>
      intro a hlegal hrun
      have hq : q ≤ 18 := hlegal q (by simp)
      have hqs : LegalPairWord qs := by
        intro r hr
        exact hlegal r (by simp [hr])
      have htail : C.base (M.run (M.step a q) qs) ≠ C.bottom := hrun
      have hstep : C.base (M.step a q) ≠ C.bottom := by
        intro h
        exact htail (base_bottom_run M C qs (M.step a q) hqs h)
      have ha : C.base a ≠ C.bottom := by
        intro h
        exact hstep (C.bottom_step a q hq h)
      change C.rank (C.base (M.run (M.step a q) qs)) =
        C.rank (C.base a) + (q :: qs).length
      rw [ih (M.step a q) hqs htail, C.step_rank a q hq ha hstep]
      simp only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A word longer than the nonbottom rank bound loses its base coordinate.
This does not collapse the other coordinates of the full DFA state. -/
theorem base_run_eq_bottom_of_length_gt_depth {N B depth : Nat} (M : DFA N)
    (C : BoundedDepthCoordinate M B depth) (xs : List Nat)
    (hlegal : LegalPairWord xs) (hlen : depth < xs.length) :
    C.base (M.run M.start xs) = C.bottom := by
  by_cases h : C.base (M.run M.start xs) = C.bottom
  · exact h
  · have hrank := base_rank_of_run_nonbottom M C xs M.start hlegal h
    have hbound := C.rank_bounded (C.base (M.run M.start xs)) h
    have hlength : xs.length ≤ depth := by
      calc
        xs.length ≤ C.rank (C.base M.start) + xs.length := by
          simpa only [Nat.zero_add] using
            Nat.add_le_add_right (Nat.zero_le (C.rank (C.base M.start))) xs.length
        _ = C.rank (C.base (M.run M.start xs)) := hrank.symm
        _ ≤ depth := hbound
    exact False.elim ((Nat.lt_irrefl depth) (Nat.lt_of_lt_of_le hlen hlength))

/-- An explicit run factorization makes equal filter outputs and equal lengths
indistinguishable after base collapse, for any length-only coordinate. -/
theorem tail_run_eq_of_filter_eq_of_length_eq
    {N B depth : Nat} {F L : Type} (M : DFA N)
    (C : BoundedDepthCoordinate M B depth)
    (filter : List Nat → F) (lengthCoordinate : Nat → L)
    (rebuild : Fin B → F → L → Fin N)
    (factor : ∀ xs : List Nat, LegalPairWord xs →
      M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter xs) (lengthCoordinate xs.length))
    (xs ys : List Nat) (hlegalx : LegalPairWord xs) (hlegaly : LegalPairWord ys)
    (hx : depth < xs.length) (hy : depth < ys.length)
    (hfilter : filter xs = filter ys) (hlength : xs.length = ys.length) :
    M.run M.start xs = M.run M.start ys := by
  calc
    M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter xs)
          (lengthCoordinate xs.length) := factor xs hlegalx
    _ = rebuild C.bottom (filter xs) (lengthCoordinate xs.length) := by
      rw [base_run_eq_bottom_of_length_gt_depth M C xs hlegalx hx]
    _ = rebuild C.bottom (filter ys) (lengthCoordinate ys.length) := by
      rw [hfilter, hlength]
    _ = rebuild (C.base (M.run M.start ys)) (filter ys)
          (lengthCoordinate ys.length) := by
      rw [base_run_eq_bottom_of_length_gt_depth M C ys hlegaly hy]
    _ = M.run M.start ys := (factor ys hlegaly).symm

/-- The two new aliases follow at depth four from two filter equalities.
The four concrete words all have length five. -/
theorem length_five_aliases {N B : Nat} {F L : Type} (M : DFA N)
    (C : BoundedDepthCoordinate M B 4)
    (filter : List Nat → F) (lengthCoordinate : Nat → L)
    (rebuild : Fin B → F → L → Fin N)
    (factor : ∀ xs : List Nat, LegalPairWord xs →
      M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter xs) (lengthCoordinate xs.length))
    (hAU : filter [7, 16, 14, 6, 1] = filter [5, 15, 15, 15, 5])
    (hVB : filter [11, 11, 12, 11, 11] = filter [11, 0, 0, 0, 11]) :
    M.run M.start [7, 16, 14, 6, 1] = M.run M.start [5, 15, 15, 15, 5] ∧
    M.run M.start [11, 11, 12, 11, 11] = M.run M.start [11, 0, 0, 0, 11] := by
  constructor
  · exact tail_run_eq_of_filter_eq_of_length_eq M C filter lengthCoordinate
      rebuild factor [7, 16, 14, 6, 1] [5, 15, 15, 15, 5]
      (by simp [LegalPairWord]) (by simp [LegalPairWord])
      (by decide) (by decide) hAU (by rfl)
  · exact tail_run_eq_of_filter_eq_of_length_eq M C filter lengthCoordinate
      rebuild factor [11, 11, 12, 11, 11] [11, 0, 0, 0, 11]
      (by simp [LegalPairWord]) (by simp [LegalPairWord])
      (by decide) (by decide) hVB (by rfl)

/-- The tail hypotheses contradict the independently supplied necessary
run-separation disjunction. This theorem supplies no Horn proof of that clause. -/
theorem length_five_tail_rejects_necessary_separation
    {N B : Nat} {F L : Type} (M : DFA N)
    (C : BoundedDepthCoordinate M B 4)
    (filter : List Nat → F) (lengthCoordinate : Nat → L)
    (rebuild : Fin B → F → L → Fin N)
    (factor : ∀ xs : List Nat, LegalPairWord xs →
      M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter xs) (lengthCoordinate xs.length))
    (hAU : filter [7, 16, 14, 6, 1] = filter [5, 15, 15, 15, 5])
    (hVB : filter [11, 11, 12, 11, 11] = filter [11, 0, 0, 0, 11]) :
    ¬ (M.run M.start [7, 16, 14, 6, 1] ≠ M.run M.start [5, 15, 15, 15, 5] ∨
       M.run M.start [11, 11, 12, 11, 11] ≠ M.run M.start [11, 0, 0, 0, 11]) := by
  intro hnecessary
  obtain ⟨hfirst, hsecond⟩ :=
    length_five_aliases M C filter lengthCoordinate rebuild factor hAU hVB
  rcases hnecessary with h | h
  · exact h hfirst
  · exact h hsecond

#print axioms base_run_eq_bottom_of_length_gt_depth
#print axioms tail_run_eq_of_filter_eq_of_length_eq
#print axioms length_five_aliases
#print axioms length_five_tail_rejects_necessary_separation

end Agent104.DFASafety.BoundedCompletionTail0001
