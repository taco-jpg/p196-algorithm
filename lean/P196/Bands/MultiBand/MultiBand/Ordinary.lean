import P196.Bands.MultiBand.MultiBand.Alignment
import P196.Dynamics.ProtectedFamilies.DigitSplit.Compatibility

/-! The complete raw transition of REPORT_215 equation(5), connected to
the original ordinary decimal step and its exact pair-word representation. -/

namespace PaperMultiBand

open Agent109

def rawWord (l : Layer) (ls : List Layer) (C : Word) (g : Nat) : Word :=
  wrap (rawExterior l.symbol l.block g) (phase l.symbol) (l.extra + g)
    (rawCore g l.symbol ls C)

theorem stepWord_source_with_clock (l : Layer) (ls : List Layer) (C : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (g : Nat)
    (hclock : Agent2Exterior.overflow l.symbol l.block = g) :
    stepWord (source (l :: ls) C) = rawWord l ls C g := by
  have h := valid_tail l ls hl
  have hg : g ≤ 1 := by rw [← hclock]; exact actual_overflow_bit l.symbol l.block h.1.1 h.1.2.1
  have hγ : (norm l.block.reverse (kOf l.symbol)).2 = g := by
    simpa only [Agent2Exterior.overflow, norm_agrees, kOf_eq_div l.symbol h.1.2.1] using hclock
  unfold stepWord
  rw [source, show l.extra + 2 = (l.extra + 1) + 1 by omega,
    normalize_wrap l.block (source ls C) l.symbol (l.extra + 1)
      h.1.1 (source_bounded ls C h.2 hC) h.1.2.1 h.1.2.2, hγ]
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · simp only [carryWord, if_pos rfl, ite_true, List.append_nil]
    rw [pair_wrap_nooverflow, rawCore_identity 0 l.symbol ls C h.2 hC (by omega)]
    simp only [rawWord, rawExterior, if_pos rfl, ite_true, Nat.add_zero]
  · simp only [carryWord, Nat.one_ne_zero, if_false]
    rw [pair_wrap_overflow, rawCore_identity 1 l.symbol ls C h.2 hC (by omega)]
    simp only [rawWord, rawExterior, Nat.one_ne_zero, if_false]

/-- Every source run has arbitrary length extra+2. The clock is computed
from the actual carry, not a supplied or guessed symbolic itinerary. -/
theorem stepWord_source (l : Layer) (ls : List Layer) (C : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) :
    stepWord (source (l :: ls) C) =
      rawWord l ls C (Agent2Exterior.overflow l.symbol l.block) :=
  stepWord_source_with_clock l ls C hl hC _ rfl

/-- Exact specialization to the repository's original ordinary decimal
reverse-and-add definition, for any literal canonical source pair word. -/
theorem ordinary_source_step (n : Nat) (l : Layer) (ls : List Layer) (C : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C)
    (hsource : pairWord n = source (l :: ls) C) :
    pairWord (Lychrel196.step n) =
      rawWord l ls C (Agent2Exterior.overflow l.symbol l.block) := by
  rw [Agent109.Compat.step_eq, pairWord_step, hsource, stepWord_source l ls C hl hC]

/-- The raw exterior is exactly the established exterior-charge module's
block; the new theorem supplies its previously separate arbitrary-band bridge. -/
theorem rawWord_exterior (l : Layer) (ls : List Layer) (C : Word)
    (hl : ValidLayer l) :
    rawWord l ls C (Agent2Exterior.overflow l.symbol l.block) =
      wrap (Agent2Exterior.rawExterior l.symbol l.block) (phase l.symbol)
        (l.extra + Agent2Exterior.overflow l.symbol l.block)
        (rawCore (Agent2Exterior.overflow l.symbol l.block) l.symbol ls C) := by
  rw [rawWord, rawExterior_agrees l.symbol l.block hl.2.1]

end PaperMultiBand

#print axioms PaperMultiBand.stepWord_source
#print axioms PaperMultiBand.ordinary_source_step
#print axioms PaperMultiBand.rawWord_exterior
