import P196.Bands.MultiBand.SuffixBudgets.Divisibility
import P196.Bands.SaturatedEightCycle.WholeWordBridge

/-! Arithmetic minima applied to actual whole-word width growth. The mod-9
charge equations and the width increment of a supplied band return are explicit
premises. This module does not claim to derive those charge equations from an
arbitrary multi-band decomposition. -/

namespace PaperSuffixBudgets

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory

/-- Returning the actual outer column cancels the potential exactly, with no
additive finite-horizon error in the width bound. -/
theorem actual_closed_outer_width_budget (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hreturn : (iterPairs q L m).2 0 = q 0) :
    2 * (iterPairs q L m).1 ≤ 2 * L + m := by
  have ht (k : Nat) :
      outerPotential ((iterPairs q L k).2 0) + k ≤ outerPotential (q 0) +
        2 * noOverflowCount (fun t => (iterPairs q L t).2)
          (fun t => (iterPairs q L t).1) k := by
    induction k with
    | zero => simp [iterPairs, noOverflowCount]
    | succ k ih =>
        have hs := outer_potential_step (iterPairs q L k).2 (iterPairs q L k).1
          (iterPairs_admissible q L k ha)
        simp only [iterPairs, noOverflowCount]
        omega
  have h := ht m
  rw [hreturn] at h
  have hw := DecimalWidthGrowth.width_count_identity q L m
  omega

/-- Equation (26), with its overflow budget proved from the actual ordinary
normalization map. The width hypothesis records the two mirrored copies of
each gain, rather than assuming the period inequality itself. -/
theorem actual_band_period_bound (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hreturn : (iterPairs q L m).2 0 = q 0)
    (labels : List Int) (gs : List Nat)
    (hwidth : (iterPairs q L m).1 = L + 2 * gs.sum)
    (hcharges : ChargeFeasible (bandCharges labels) gs) :
    4 * optimalTotal (bandModuli labels) ≤ m := by
  have hb := actual_closed_outer_width_budget q L m ha hreturn
  have hm := (band_exact_minimum labels).2.2 gs hcharges
  omega

/-- The paper's saturation correction. When the optimum is odd and divisible
by three, a six-phase return with a closed actual three-column prefix must
exceed the basic lower bound by at least six. -/
theorem actual_prefix_period_bound (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hreturn : P196.Agent4.WholeWord.prefix3 (iterPairs q L m).2 =
      P196.Agent4.WholeWord.prefix3 q)
    (labels : List Int) (gs : List Nat)
    (hwidth : (iterPairs q L m).1 = L + 2 * gs.sum)
    (hcharges : ChargeFeasible (bandCharges labels) gs)
    (hthree : optimalTotal (bandModuli labels) % 3 = 0)
    (hodd : optimalTotal (bandModuli labels) % 2 = 1) (hsix : m % 6 = 0) :
    4 * optimalTotal (bandModuli labels) + 6 ≤ m := by
  have houter : (iterPairs q L m).2 0 = q 0 := congrArg (fun p => p.a) hreturn
  have hb := actual_closed_outer_width_budget q L m ha houter
  have hm := (band_exact_minimum labels).2.2 gs hcharges
  have hne : m ≠ 4 * optimalTotal (bandModuli labels) := by
    intro he
    have hs := P196.Agent4.WholeWord.actual_saturated_prefix_return q L m ha hL
      hreturn (by omega)
    omega
  omega

/-- Ordinary integer specialization. Its returned prefix, width, and all
normalization states are those of the actual canonical decimal orbit. -/
theorem numeric_band_period_bounds (n : Nat) (d : Nat → Nat) (L m : Nat)
    (hc : Canonical n d L) (hL : 3 ≤ L) :
    ∃ e W, Canonical (Lychrel196.orbit n m) e W ∧
      ∀ labels gs, ChargeFeasible (bandCharges labels) gs →
        W = L + 2 * gs.sum →
        P196.Agent4.WholeWord.prefix3 (columnSum e W) =
          P196.Agent4.WholeWord.prefix3 (columnSum d L) →
        4 * optimalTotal (bandModuli labels) ≤ m ∧
          (optimalTotal (bandModuli labels) % 3 = 0 →
            optimalTotal (bandModuli labels) % 2 = 1 → m % 6 = 0 →
            4 * optimalTotal (bandModuli labels) + 6 ≤ m) := by
  let q := columnSum d L
  have ha := NormalizationBridge.canonical_admissible n d L hc
  obtain ⟨e, he, hr⟩ := iterPairs_representation n d q L m hc (fun _ _ => rfl)
  refine ⟨e, (iterPairs q L m).1, he, ?_⟩
  intro labels gs hcharges hwidth hreturn
  have hw := P196.Agent4.WholeWord.iterPairs_width_ge q L m
  have hp : P196.Agent4.WholeWord.prefix3 (columnSum e (iterPairs q L m).1) =
      P196.Agent4.WholeWord.prefix3 (iterPairs q L m).2 := by
    unfold P196.Agent4.WholeWord.prefix3
    rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega)]
  rw [hp] at hreturn
  have houter : (iterPairs q L m).2 0 = q 0 := congrArg (fun p => p.a) hreturn
  exact ⟨actual_band_period_bound q L m ha houter labels gs hwidth hcharges,
    fun h3 h2 h6 => actual_prefix_period_bound q L m ha hL hreturn labels gs
      hwidth hcharges h3 h2 h6⟩

end PaperSuffixBudgets

#print axioms PaperSuffixBudgets.actual_closed_outer_width_budget
#print axioms PaperSuffixBudgets.actual_band_period_bound
#print axioms PaperSuffixBudgets.actual_prefix_period_bound
#print axioms PaperSuffixBudgets.numeric_band_period_bounds
