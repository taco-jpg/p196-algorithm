import P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine
import P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor

/-!
SOURCE_ONLY_NATIVE_PENDING.
Retain the accepted two-edge predecessor structure for a supplied actual
decimal196 canonical ancestor. The independently reviewed actual135914
exclusion removes only its growing fourth4 alternative.
The existing width and complete finite join hypotheses remain explicit.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The complete original two-edge support is retained. On the growing
earlier edge, the actual196 ancestor has only the fourth9 profile. -/
theorem actual196_two_predecessor_growth_fourth_nine
    (k : Nat) (d a b : Nat → Nat) (L W : Nat)
    (hcan : Canonical (orbit 196 k) d L)
    (hrep : ∀ i, i < L → columnSum d L i = a i)
    (hL : 4 ≤ L) (hW : nextWidth a L = W)
    (hab : ∀ i, i < W → nextColumns a L i = b i)
    (hc : carry b W = 0)
    (h0 : nextColumns b W 0 = 9)
    (h1 : nextColumns b W 1 = 9)
    (h2 : nextColumns b W 2 = 10)
    (h3 : nextColumns b W 3 = 9) :
    Admissible W b ∧ NineNineTenNineNongrowthEntry b W ∧
    SecondPredecessorSupport a L b W ∧
    (carry a L = 1 →
      W = L+1 ∧ b 1 = 9 ∧ b 2 = 15 ∧ b 3 = 9 ∧
      PrefixCarryProfile a L 13 5 9 9 1 0 0 0 0 1 1 1) := by
  have ha : Admissible L a :=
    NormalizationBridge.admissible_congr L (columnSum d L) a
      (NormalizationBridge.canonical_admissible (orbit 196 k) d L hcan) hrep
  obtain ⟨hb, hEntry, hSupport⟩ :=
    nine_nine_ten_nine_two_predecessor_structure
      a b L W ha hL hW hab hc h0 h1 h2 h3
  refine ⟨hb, hEntry, hSupport, ?_⟩
  intro hGrowth
  rcases hSupport with ⟨hNongrowth, _⟩ |
      ⟨_, hWidth, hb1, hb2, hCases⟩
  · omega
  · rcases hCases with ⟨_, hProfile, _⟩ | ⟨hb3, hProfile⟩
    · exact False.elim
        (actual196_pair_thirteen_five_nine_fourteen_impossible
          k d a L hcan hrep
          hProfile.1 hProfile.2.1 hProfile.2.2.1 hProfile.2.2.2.1)
    · exact ⟨hWidth, hb1, hb2, hb3, hProfile⟩

/-- If the intermediate fourth coefficient is4, its earlier actual196
edge is nongrowing and retains the complete2,4,17,11 carry profile. -/
theorem actual196_two_predecessor_fourth_four_forces_nongrowth
    (k : Nat) (d a b : Nat → Nat) (L W : Nat)
    (hcan : Canonical (orbit 196 k) d L)
    (hrep : ∀ i, i < L → columnSum d L i = a i)
    (hL : 4 ≤ L) (hW : nextWidth a L = W)
    (hab : ∀ i, i < W → nextColumns a L i = b i)
    (hc : carry b W = 0)
    (h0 : nextColumns b W 0 = 9)
    (h1 : nextColumns b W 1 = 9)
    (h2 : nextColumns b W 2 = 10)
    (h3 : nextColumns b W 3 = 9)
    (hFour : b 3 = 4) :
    Admissible W b ∧ NineNineTenNineNongrowthEntry b W ∧
    carry a L = 0 ∧ W = L ∧ b 1 = 9 ∧ b 2 = 15 ∧
    PrefixCarryProfile a L 2 4 17 11 0 0 1 1 0 1 1 1 := by
  obtain ⟨hb, hEntry, hSupport, hGrowing⟩ :=
    actual196_two_predecessor_growth_fourth_nine
      k d a b L W hcan hrep hL hW hab hc h0 h1 h2 h3
  rcases hSupport with ⟨hNongrowth, hWidth, hCases⟩ | ⟨hGrowth, _⟩
  · rcases hCases with ⟨hb1, hb2, hFourth⟩ | ⟨_, _, hb3, _⟩
    · rcases hFourth with ⟨_, hProfile⟩ | ⟨hb3, _⟩
      · exact ⟨hb, hEntry, hNongrowth, hWidth, hb1, hb2, hProfile⟩
      · omega
    · omega
  · have hNine : b 3 = 9 := (hGrowing hGrowth).2.2.2.1
    omega

#print axioms actual196_two_predecessor_growth_fourth_nine
#print axioms actual196_two_predecessor_fourth_four_forces_nongrowth

end P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor
