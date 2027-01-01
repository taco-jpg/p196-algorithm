import P196.Automata.FoldedTransducer.HomogeneousIntervals.AcceptedCuts

/-!
A finite DFA supplies an internal positive repeat in a sufficiently long
actual constant run. The cut is selected inside that run; recurrence of an
arbitrarily prescribed cut state is not assumed. Existing original insertion
theorems then preserve the same actual exterior and terminal for all multiples
of the selected period. Pumped words are accepted by the same closed DFA,
but are not asserted to occur on the actual trajectory.
-/
namespace P196.OriginalArithmeticGuard.ActualStockPump

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.AcceptedStockCut

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem cut_loop_multiples {N : Nat} (M : DFA N)
    (digit L : Nat) (q : Nat → Nat) (cut p : Nat)
    (hloop : CutLoop M digit L q cut p) (k : Nat) :
    CutLoop M digit L q cut (k * p) := by
  unfold CutLoop at hloop ⊢
  induction k with
  | zero =>
      simp only [Nat.zero_mul, List.replicate_zero, DFA.run_nil]
  | succ k ih =>
      rw [Nat.succ_mul, ← List.replicate_append_replicate, M.run_append, ih, hloop]

/-- The repeat is between literal prefix states within this constant run.
The existing finite-cardinality theorem supplies the collision. -/
theorem actual_constant_cut_period {N : Nat} (M : DFA N)
    (digit L : Nat) (q : Nat → Nat) (a : Nat)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit) :
    ∃ b p : Nat, b < N ∧ 0 < p ∧ b + p ≤ N ∧
      ∀ k : Nat, CutLoop M digit L q (a + b + 1) (k * p) := by
  classical
  let f : Fin (N + 1) → Fin N := fun j =>
    M.run M.start (inputWindow q 0 (a + j.val + 1))
  have hex : ∃ i j : Fin (N + 1), i.val < j.val ∧ f i = f j := by
    apply Classical.byContradiction
    intro hn
    have hinj : ∀ i j, f i = f j → i = j := by
      intro i j he
      by_cases hij : i.val < j.val
      · exact False.elim (hn ⟨i, j, hij, he⟩)
      by_cases hji : j.val < i.val
      · exact False.elim (hn ⟨j, i, hji, he.symm⟩)
      exact Fin.ext (by omega)
    have hcard := fin_injective_le (N + 1) N f hinj
    omega
  obtain ⟨i, j, hij, he⟩ := hex
  let p := j.val - i.val
  have hp : 0 < p := by
    dsimp only [p]
    omega
  have hsum : i.val + p = j.val := by
    dsimp only [p]
    omega
  have hjN : j.val ≤ N := by omega
  have hlo : CutLoop M digit L q (a + i.val + 1) p := by
    apply cut_loop_of_actual_repeat M digit L q (a + i.val + 1) p
    · intro k hk
      have hidx : i.val + 1 + k < N + 2 := by omega
      simpa only [Nat.add_assoc] using hstock (i.val + 1 + k) hidx
    · have hpos : a + i.val + 1 + p = a + j.val + 1 := by omega
      rw [hpos]
      exact he.symm
  refine ⟨i.val, p, by omega, hp, by omega, ?_⟩
  intro k
  exact cut_loop_multiples M digit L q (a + i.val + 1) p hlo k

/-- Actual reserve produces a positive period and a valid internal cut.
Every multiple preserves the complete original eighteen insertion semantics
and acceptance in the SAME closed DFA. -/
theorem actual_eighteen_pump {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = 18) :
    ∃ i p : Nat, a ≤ i ∧ i < a + N ∧ 0 < p ∧ p ≤ N ∧
      ∀ k : Nat,
        Ready (cutInput 18 L q (i + 1) (k * p)) ∧
        M.accepts (cutInput 18 L q (i + 1) (k * p)) ∧
        stepWord (cutInput 18 L q (i + 1) (k * p)) =
          cutOutput 18 L q (i + 1) (k * p) ∧
        M.accepts (cutOutput 18 L q (i + 1) (k * p)) := by
  obtain ⟨b, p, hb, hp, hbp, hlo⟩ :=
    actual_constant_cut_period M 18 L q a hstock
  have hi : a + b + 1 < L / 2 := by omega
  have hfirst : q (a + b) = 18 := hstock b (by omega)
  have hsecond : q (a + b + 1) = 18 := by
    simpa only [Nat.add_assoc] using hstock (b + 1) (by omega)
  refine ⟨a + b, p, by omega, by omega, hp, by omega, ?_⟩
  intro k
  exact actual_eighteen_accepted_cut M hc L q ha haccept (a + b) hi
    hfirst hsecond (k * p) (hlo k)

/-- The nine case keeps the selected cut's original low/high carry bits.
Its inserted output digit can be zero, nine, or eighteen; no stock-mask
preservation or actual occurrence of pumped words is asserted. -/
theorem actual_nine_pump {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = 9) :
    ∃ i p : Nat, a ≤ i ∧ i < a + N ∧ 0 < p ∧ p ≤ N ∧
      ∀ k : Nat,
        Ready (cutInput 9 L q (i + 1) (k * p)) ∧
        M.accepts (cutInput 9 L q (i + 1) (k * p)) ∧
        stepWord (cutInput 9 L q (i + 1) (k * p)) =
          cutOutput (nineDigit (actualState L q i).low
            (actualState L q i).high) L q (i + 1) (k * p) ∧
        M.accepts (cutOutput (nineDigit (actualState L q i).low
          (actualState L q i).high) L q (i + 1) (k * p)) := by
  obtain ⟨b, p, hb, hp, hbp, hlo⟩ :=
    actual_constant_cut_period M 9 L q a hstock
  have hi : a + b < L / 2 := by omega
  have hfirst : q (a + b) = 9 := hstock b (by omega)
  refine ⟨a + b, p, by omega, by omega, hp, by omega, ?_⟩
  intro k
  exact actual_nine_accepted_cut M hc L q ha haccept (a + b) hi
    hfirst (k * p) (hlo k)

#print axioms actual_constant_cut_period
#print axioms actual_eighteen_pump
#print axioms actual_nine_pump

end P196.OriginalArithmeticGuard.ActualStockPump
