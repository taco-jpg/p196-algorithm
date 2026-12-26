import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric
import P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineEighteenTwoIncoming
import P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingNumeric
import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming

/-!
SOURCE_ONLY_NATIVE_PENDING.

This module composes four public actual-orbit exclusions.
It retains the caller's canonical digit function and all ten inputs.
The five cases are necessary restrictions only; no occurrence or
complete incoming realization is asserted.
The fifth-column conclusion retains its explicit width5 guard.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineEighteenTwoIncoming
open P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingNumeric
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Necessary alternatives for columns1..3 after the caller fixes outer coefficient10.
The alternatives assert no orbit occurrence or incoming realization. -/
def OuterTenNecessaryPrefixCases (q : Nat → Nat) : Prop :=
  (q 1 = 5 ∧ q 2 = 0 ∧ q 3 = 9) ∨
  (q 1 = 5 ∧ q 2 = 9 ∧ q 3 = 9) ∨
  (q 1 = 14 ∧ q 2 = 0 ∧ q 3 = 9) ∨
  (q 1 = 14 ∧ q 2 = 0 ∧ q 3 = 18) ∨
  (q 1 = 14 ∧ q 2 = 9 ∧ q 3 = 9)

/-- A necessary five-case reduction of the eight stated outer-ten prefix choices,
with the existing fifth-column exclusion retained under its original guard. -/
theorem actual196_outer_ten_necessary_prefix_cases
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 5 ∨ columnSum d L 1 = 14)
    (h2 : columnSum d L 2 = 0 ∨ columnSum d L 2 = 9)
    (h3 : columnSum d L 3 = 9 ∨ columnSum d L 3 = 18) :
    OuterTenNecessaryPrefixCases (columnSum d L) ∧
      (5 ≤ L →
        columnSum d L 1 = 5 →
        columnSum d L 2 = 0 →
        columnSum d L 3 = 9 →
        columnSum d L 4 ≠ 0) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  refine ⟨?_, ?_⟩
  · unfold OuterTenNecessaryPrefixCases
    rcases h1 with h15 | h114
    · rcases h2 with h20 | h29
      · rcases h3 with h39 | h318
        · exact Or.inl ⟨h15, h20, h39⟩
        · exact False.elim
            (actual196_ten_five_zero_eighteen_impossible
              k d L hk hd hL h0 h15 h20 h318)
      · rcases h3 with h39 | h318
        · exact Or.inr (Or.inl ⟨h15, h29, h39⟩)
        · exact False.elim
            (actual196_ten_five_nine_eighteen_impossible
              k d L hk2 hd hL h0 h15 h29 h318)
    · rcases h2 with h20 | h29
      · rcases h3 with h39 | h318
        · exact Or.inr (Or.inr (Or.inl ⟨h114, h20, h39⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h114, h20, h318⟩)))
      · rcases h3 with h39 | h318
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h114, h29, h39⟩)))
        · exact False.elim
            (actual196_ten_fourteen_nine_eighteen_impossible
              k d L hk1 hd hL h0 h114 h29 h318)
  · intro hL5 h15 h20 h39 h40
    exact actual196_ten_five_zero_nine_zero_impossible
      k d L hk2 hd hL5 h0 h15 h20 h39 h40

#print axioms actual196_outer_ten_necessary_prefix_cases

end P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes
