import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock
import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry

/-!
SOURCE_ONLY_NATIVE_PENDING.

Compose the two incoming-clock branches for the SAME four supplied rows.
All admissibility, width, finite-join and target-output hypotheses are retained.
No incoming-clock premise, orbit occurrence or predecessor existence is added.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Every supplied four-row history with output13,5,9,(9 or14) retains the
complete entry predicate and forces output9, source coefficient9 and the
actual fourth carry cuts1/0, without an assumption on the incoming clock. -/
theorem thirteen_five_nine_four_row_entry_has_fourth_nine
    (r h q a : Nat → Nat) (R H Q A : Nat)
    (hr : Admissible R r) (hh : Admissible H h)
    (hq : Admissible Q q) (ha : Admissible A a) (hA : 5 ≤ A)
    (hwRH : nextWidth r R = H)
    (hrh : ∀ i, i < H → nextColumns r R i = h i)
    (hwHQ : nextWidth h H = Q)
    (hhq : ∀ i, i < Q → nextColumns h H i = q i)
    (hwQA : nextWidth q Q = A)
    (hqa : ∀ i, i < A → nextColumns q Q i = a i)
    (h0 : nextColumns a A 0 = 13)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14) :
    ThirteenFiveNinePredecessorEntry a A ∧
    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧
    carry a 4 = 1 ∧ carry a (A-4) = 0 := by
  obtain ⟨hEntry, hCases⟩ :=
    thirteen_five_nine_incoming_clock_split
      q a Q A hq ha hA hwQA hqa h0 h1 h2 h3
  rcases hCases with hqNG | hqG
  · obtain ⟨_, _, _, _, _, _, _, hOutput, hA3, _, hLow, hHigh, _, _⟩ :=
      thirteen_five_nine_nongrowth_ancestry_entry
        r h q a R H Q A hr hh hq ha hA hwRH hrh hwHQ hhq hwQA hqa
        hqNG h0 h1 h2 h3
    exact ⟨hEntry, hOutput, hA3, hLow, hHigh⟩
  · obtain ⟨_, hA3, hOutput, hLow, hHigh⟩ := hqG
    exact ⟨hEntry, hOutput, hA3, hLow, hHigh⟩

#print axioms thirteen_five_nine_four_row_entry_has_fourth_nine

end P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry
