import P196.Automata.FoldedTransducer.HomogeneousIntervals.DFAStockPump
import P196.Automata.FoldedTransducer.HomogeneousIntervals.ScalarInterior

/-!
One original full-word pumping interface for every constant coefficient.
The 9/18 cases reuse their existing exact insertion rules. All other labels
use the scalar cut state. The same actual exterior, center, terminal and
closed DFA are retained; accepted pumped words are not actual-orbit witnesses.
-/
namespace P196.OriginalArithmeticGuard.AllLabelStockPump

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior
open P196.OriginalArithmeticGuard.AcceptedStockCut
open P196.OriginalArithmeticGuard.ActualStockPump
open P196.OriginalArithmeticGuard.OriginalScalarInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem actual_scalar_accepted_cut {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q))
    (digit : Nat) (hd : ScalarLabel digit)
    (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = digit) (hsecond : q (i + 1) = digit) (n : Nat)
    (hloop : CutLoop M digit L q (i + 1) n) :
    Ready (cutInput digit L q (i + 1) n) ∧
      M.accepts (cutInput digit L q (i + 1) n) ∧
      stepWord (cutInput digit L q (i + 1) n) =
        cutOutput (scalarDigit digit) L q (i + 1) n ∧
      M.accepts (cutOutput (scalarDigit digit) L q (i + 1) n) := by
  have hs := actual_scalar_insertion L q ha digit hd i hi hfirst hsecond n
  have hr : Ready (cutInput digit L q (i + 1) n) := by
    simpa only [cutInput] using hs.1
  have he : stepWord (cutInput digit L q (i + 1) n) =
      cutOutput (scalarDigit digit) L q (i + 1) n := by
    simpa only [cutInput, cutOutput] using hs.2
  have hm := cutInput_accepted M digit L q (i + 1) n
    (by omega) haccept hloop
  have hout := ready_step_accepted M hc hr hm
  rw [he] at hout
  exact ⟨hr, hm, he, hout⟩

theorem actual_scalar_pump {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a digit : Nat)
    (hd : ScalarLabel digit)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit) :
    ∃ i p : Nat, a ≤ i ∧ i < a + N ∧ 0 < p ∧ p ≤ N ∧
      ∀ k : Nat,
        Ready (cutInput digit L q (i + 1) (k * p)) ∧
        M.accepts (cutInput digit L q (i + 1) (k * p)) ∧
        stepWord (cutInput digit L q (i + 1) (k * p)) =
          cutOutput (scalarDigit digit) L q (i + 1) (k * p) ∧
        M.accepts (cutOutput (scalarDigit digit) L q (i + 1) (k * p)) := by
  obtain ⟨b, p, hb, hp, hbp, hlo⟩ :=
    actual_constant_cut_period M digit L q a hstock
  have hi : a + b + 1 < L / 2 := by omega
  have hfirst : q (a + b) = digit := hstock b (by omega)
  have hsecond : q (a + b + 1) = digit := by
    simpa only [Nat.add_assoc] using hstock (b + 1) (by omega)
  refine ⟨a + b, p, by omega, by omega, hp, by omega, ?_⟩
  intro k
  exact actual_scalar_accepted_cut M hc L q ha haccept digit hd
    (a + b) hi hfirst hsecond (k * p) (hlo k)

def pumpOutputDigit (digit L : Nat) (q : Nat → Nat) (i : Nat) : Nat :=
  if digit = 9 then
    nineDigit (actualState L q i).low (actualState L q i).high
  else if digit = 18 then 18
  else scalarDigit digit

/-- No restriction to a chosen cap pattern or to coefficient 9/18.
The coefficient bound is derived from this SAME original admissible row. -/
theorem actual_constant_pump {N : Nat} (M : DFA N) (hc : Closed M)
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (haccept : M.accepts (foldPrefix L q)) (a digit : Nat)
    (hreserve : a + (N + 2) ≤ L / 2)
    (hstock : ∀ j : Nat, j < N + 2 → q (a + j) = digit) :
    ∃ i p : Nat, a ≤ i ∧ i < a + N ∧ 0 < p ∧ p ≤ N ∧
      ∀ k : Nat,
        Ready (cutInput digit L q (i + 1) (k * p)) ∧
        M.accepts (cutInput digit L q (i + 1) (k * p)) ∧
        stepWord (cutInput digit L q (i + 1) (k * p)) =
          cutOutput (pumpOutputDigit digit L q i) L q (i + 1) (k * p) ∧
        M.accepts (cutOutput (pumpOutputDigit digit L q i) L q (i + 1) (k * p)) := by
  have hfirst : q a = digit := by
    simpa only [Nat.add_zero] using hstock 0 (by omega)
  have hbound : digit ≤ 18 := by
    rw [← hfirst]
    exact ha.2.2.1 a (by omega)
  by_cases h9 : digit = 9
  · have hstock9 : ∀ j : Nat, j < N + 2 → q (a + j) = 9 := by
      intro j hj
      exact (hstock j hj).trans h9
    simpa only [h9, pumpOutputDigit, if_pos (show (9 : Nat) = 9 from rfl)] using
      actual_nine_pump M hc L q ha haccept a hreserve hstock9
  · by_cases h18 : digit = 18
    · have hstock18 : ∀ j : Nat, j < N + 2 → q (a + j) = 18 := by
        intro j hj
        exact (hstock j hj).trans h18
      have hn : ¬ (18 : Nat) = 9 := by decide
      simpa only [h18, pumpOutputDigit, if_neg hn,
        if_pos (show (18 : Nat) = 18 from rfl)] using
        actual_eighteen_pump M hc L q ha haccept a hreserve hstock18
    · have hd : ScalarLabel digit := by
        unfold ScalarLabel
        omega
      simpa only [pumpOutputDigit, if_neg h9, if_neg h18] using
        actual_scalar_pump M hc L q ha haccept a digit hd hreserve hstock

#print axioms actual_scalar_accepted_cut
#print axioms actual_scalar_pump
#print axioms actual_constant_pump

end P196.OriginalArithmeticGuard.AllLabelStockPump
