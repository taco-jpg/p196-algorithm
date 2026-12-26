import Lean
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne

/-!
SOURCE_ONLY_NATIVE_PENDING.

The three central-zero tail choices reuse the imported pair entry,
nine transitions and empty-prefix certificates. The complete physical
hypotheses and target suffix are retained. No finite checker is copied
or newly evaluated, and no occurrence in the orbit of 196 is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Ordinary aliases to the public support declarations exported by
ZeroGapNineFifteenGrowingCentralOne. -/
private abbrev PairState :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.PairState
private abbrev actualPair :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.actualPair
private abbrev pairNine :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.pairNine
private abbrev pairAfterFour :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.pairAfterFour
private abbrev pairAfterEight :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.pairAfterEight
private abbrev pair_physical_transfer :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.pair_physical_transfer
private abbrev pair_initial :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.pair_initial
private abbrev pair_nine :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.pair_nine
private abbrev pair_four :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.pair_four
private abbrev pair_eight :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.pair_eight
private abbrev afterSeventeen :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.afterSeventeen
private abbrev eight_sixteen_reject :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.eight_sixteen_reject
private abbrev seventeen_entry :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.seventeen_entry
private abbrev seventeen_seven_reject :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.seventeen_seven_reject

/-- The three central-zero tail choices 000,010,100 cannot follow
a growing immediate predecessor of the same nongrowing nine entry. -/
theorem growing_nine_entry_other_tail_central_zero_impossible
    (b p : Nat → Nat) (B W j : Nat)
    (hb : Admissible B b) (hp : Admissible W p)
    (hj : 14 ≤ j)
    (hbG : carry b B = 1) (hpNG : carry p W = 0)
    (hw : nextWidth b B = W)
    (hbp : ∀ i, i < W → nextColumns b B i = p i)
    (hgeom : W = 2*j+14) (hpNine : p 1 = 9)
    (hhead : nextColumns p W 0 = 9 ∧
      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)
    (hTail : nextColumns p W j = 4 ∧
      ((nextColumns p W (j+1) = 8 ∧
        (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16)) ∨
       (nextColumns p W (j+1) = 17 ∧
        nextColumns p W (j+2) = 7)) ∧
      nextColumns p W (j+3) = 5 ∧
      nextColumns p W (j+4) = 9 ∧
      nextColumns p W (j+5) = 13 ∧
      nextColumns p W (j+6) = 2) : False := by
  have hW : W = B+1 := by
    simpa only [nextWidth, hbG, Nat.one_ne_zero, if_false] using hw.symm
  subst hW
  have hB4 : 4 ≤ B := by omega
  have hj4 : 4 ≤ j := by omega
  have hroom : j+6 < B := by omega
  obtain ⟨h0, h1, h2⟩ := hhead
  obtain ⟨hFour, hChoices, hFive, hNineTail, hThirteen, hTwo⟩ := hTail
  obtain ⟨hpEntry, hentry, hsupport⟩ :=
    nine_nine_ten_nine_two_predecessor_structure b p B (B+1)
      hb hB4 hw hbp hpNG h0 h1 h2
      (hNines 3 (by decide) (by omega))
  have hstart : actualPair b p B 4 ∈ pairNine :=
    pair_initial b p B hbG hpNine hentry hsupport
  have reach : ∀ n, n+4 ≤ j → actualPair b p B (n+4) ∈ pairNine := by
    intro n
    induction n with
    | zero =>
      intro _
      exact hstart
    | succ n ih =>
      intro hn
      have hs := ih (by omega)
      have ht := pair_physical_transfer b p B hb hp hbG hpNG hbp
        (n+4) (by omega) (by omega) pairNine pairNine 9 pair_nine hs
        (hNines (n+4) (by omega) (by omega))
      change actualPair b p B ((n+1)+4) ∈ pairNine
      have hiEq : (n+1)+4 = (n+4)+1 := by omega
      rw [hiEq]
      exact ht
  have hAt : actualPair b p B j ∈ pairNine := by
    have hs := reach (j-4) (by omega)
    have hiEq : j-4+4 = j := by omega
    simpa only [hiEq] using hs
  have hAfterFour : actualPair b p B (j+1) ∈ pairAfterFour :=
    pair_physical_transfer b p B hb hp hbG hpNG hbp
      j (by omega) (by omega) pairNine pairAfterFour 4 pair_four hAt hFour
  rcases hChoices with ⟨hEight, hSecond⟩ | ⟨hSeventeen, hSeven⟩
  · rcases hSecond with hSeven | hSixteen
    · exact growing_nine_entry_four_eight_seven_five_impossible
        b p B j hb hj4 (by omega) hbG hpNG hbp hpNine
        h0 h1 h2 hNines hFour hEight hSeven hFive
    · have hAfterEight : actualPair b p B (j+2) ∈ pairAfterEight :=
        pair_physical_transfer b p B hb hp hbG hpNG hbp
          (j+1) (by omega) (by omega) pairAfterFour pairAfterEight 8
          pair_eight hAfterFour hEight
      have hEmpty : actualPair b p B (j+3) ∈ ([] : List PairState) :=
        pair_physical_transfer b p B hb hp hbG hpNG hbp
          (j+2) (by omega) (by omega) pairAfterEight [] 16
          eight_sixteen_reject hAfterEight hSixteen
      simpa using hEmpty
  · have hAfterSeventeen : actualPair b p B (j+2) ∈ afterSeventeen :=
      pair_physical_transfer b p B hb hp hbG hpNG hbp
        (j+1) (by omega) (by omega) pairAfterFour afterSeventeen 17
        seventeen_entry hAfterFour hSeventeen
    have hEmpty : actualPair b p B (j+3) ∈ ([] : List PairState) :=
      pair_physical_transfer b p B hb hp hbG hpNG hbp
        (j+2) (by omega) (by omega) afterSeventeen [] 7
        seventeen_seven_reject hAfterSeventeen hSeven
    simpa using hEmpty

#print axioms growing_nine_entry_other_tail_central_zero_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero
