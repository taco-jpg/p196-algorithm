import Lean
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive

/-!
SOURCE_ONLY_NATIVE_PENDING.

The accepted growing-pair state, entry classification, nine transition
and physical transfer are referenced as their imported kernel constants.
Only the alternate suffix certificates and the width-implied meeting of
the actual p carry ports are new. No earlier or later row is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Resolve a private declaration from the fixed accepted module using
the Lean 4.19 private-name constructor and actual environment lookup. -/
open Lean Elab Term in
elab "acceptedBc77% " n:ident : term => do
  let moduleName := `P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive
  Lean.Elab.Term.mkConst (Lean.mkPrivateNameCore moduleName (moduleName ++ n.getId))

private abbrev PairState := acceptedBc77% PairState
private abbrev actualPair := acceptedBc77% actualPair
private abbrev pairNine := acceptedBc77% pairNine
private abbrev pairAfterFour := acceptedBc77% pairAfterFour
private abbrev pairAfterEight := acceptedBc77% pairAfterEight
private abbrev pairCheck := acceptedBc77% pairCheck
private abbrev pair_physical_transfer := acceptedBc77% pair_physical_transfer
private abbrev pair_initial := acceptedBc77% pair_initial
private abbrev pair_nine := acceptedBc77% pair_nine
private abbrev pair_four := acceptedBc77% pair_four
private abbrev pair_eight := acceptedBc77% pair_eight

private def afterSeventeen : List PairState := [
  ⟨6, 0, 0, 0, 0⟩,
  ⟨6, 0, 1, 0, 0⟩,
  ⟨15, 1, 0, 0, 0⟩,
  ⟨15, 1, 1, 0, 0⟩
]

private def cut3 : List PairState := [
  ⟨2, 0, 0, 0, 0⟩,
  ⟨2, 0, 1, 0, 0⟩,
  ⟨11, 1, 0, 0, 0⟩,
  ⟨11, 1, 1, 0, 0⟩
]

private def cut4 : List PairState := [
  ⟨0, 0, 0, 0, 1⟩,
  ⟨0, 0, 1, 0, 1⟩,
  ⟨9, 1, 1, 0, 1⟩
]

private def cut5 : List PairState := [
  ⟨9, 0, 0, 0, 1⟩,
  ⟨18, 1, 0, 0, 1⟩,
  ⟨18, 1, 1, 0, 1⟩
]

private def cut6 : List PairState := [
  ⟨7, 0, 0, 1, 1⟩,
  ⟨7, 0, 1, 1, 1⟩,
  ⟨16, 1, 0, 1, 1⟩,
  ⟨16, 1, 1, 1, 1⟩
]

private def centralAfter : List PairState := [
  ⟨8, 0, 0, 1, 0⟩,
  ⟨8, 0, 1, 1, 0⟩,
  ⟨17, 1, 0, 1, 0⟩,
  ⟨17, 1, 1, 1, 0⟩
]

private theorem eight_sixteen_reject :
    pairCheck pairAfterEight [] 16 = true := by decide

private theorem seventeen_entry :
    pairCheck pairAfterFour afterSeventeen 17 = true := by decide

private theorem seventeen_seven_reject :
    pairCheck afterSeventeen [] 7 = true := by decide

private theorem transition_two :
    pairCheck afterSeventeen cut3 16 = true := by decide

private theorem transition_three :
    pairCheck cut3 cut4 5 = true := by decide

private theorem transition_four :
    pairCheck cut4 cut5 9 = true := by decide

private theorem transition_five :
    pairCheck cut5 cut6 13 = true := by decide

private theorem transition_six :
    pairCheck cut6 centralAfter 11 = true := by decide

private theorem central_ports_differ :
    centralAfter.all (fun s => decide (s.pLow ≠ s.pHigh)) = true := by decide

/-- All four choices of the complete central-one suffix are impossible
for a growing immediate predecessor of the same nongrowing nine entry.
The only meeting condition comes from the supplied even target width. -/
theorem growing_nine_entry_alternate_tail_central_one_impossible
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
      (nextColumns p W (j+1) = 8 ∨ nextColumns p W (j+1) = 17) ∧
      (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16) ∧
      nextColumns p W (j+3) = 5 ∧
      nextColumns p W (j+4) = 9 ∧
      nextColumns p W (j+5) = 13 ∧
      nextColumns p W (j+6) = 11) : False := by
  have hW : W = B+1 := by
    simpa only [nextWidth, hbG, Nat.one_ne_zero, if_false] using hw.symm
  subst hW
  have hB4 : 4 ≤ B := by omega
  have hj4 : 4 ≤ j := by omega
  have hroom : j+6 < B := by omega
  have hmid : (B+1)-(j+7) = j+7 := by omega
  obtain ⟨h0, h1, h2⟩ := hhead
  obtain ⟨hFour, hEight, hSeven, hFive, hNineTail, hThirteen, hEleven⟩ := hTail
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
  rcases hEight with hEight | hSeventeen
  · rcases hSeven with hSeven | hSixteen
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
    rcases hSeven with hSeven | hSixteen
    · have hEmpty : actualPair b p B (j+3) ∈ ([] : List PairState) :=
        pair_physical_transfer b p B hb hp hbG hpNG hbp
          (j+2) (by omega) (by omega) afterSeventeen [] 7
          seventeen_seven_reject hAfterSeventeen hSeven
      simpa using hEmpty
    · have hCut3 : actualPair b p B (j+3) ∈ cut3 :=
        pair_physical_transfer b p B hb hp hbG hpNG hbp
          (j+2) (by omega) (by omega) afterSeventeen cut3 16
          transition_two hAfterSeventeen hSixteen
      have hCut4 : actualPair b p B (j+4) ∈ cut4 :=
        pair_physical_transfer b p B hb hp hbG hpNG hbp
          (j+3) (by omega) (by omega) cut3 cut4 5
          transition_three hCut3 hFive
      have hCut5 : actualPair b p B (j+5) ∈ cut5 :=
        pair_physical_transfer b p B hb hp hbG hpNG hbp
          (j+4) (by omega) (by omega) cut4 cut5 9
          transition_four hCut4 hNineTail
      have hCut6 : actualPair b p B (j+6) ∈ cut6 :=
        pair_physical_transfer b p B hb hp hbG hpNG hbp
          (j+5) (by omega) (by omega) cut5 cut6 13
          transition_five hCut5 hThirteen
      have hCentral : actualPair b p B (j+7) ∈ centralAfter :=
        pair_physical_transfer b p B hb hp hbG hpNG hbp
          (j+6) (by omega) hroom cut6 centralAfter 11
          transition_six hCut6 hEleven
      have ht := central_ports_differ
      simp only [List.all_eq_true] at ht
      have hUnequal : (actualPair b p B (j+7)).pLow ≠
          (actualPair b p B (j+7)).pHigh :=
        of_decide_eq_true (ht (actualPair b p B (j+7)) hCentral)
      apply hUnequal
      change carry p (j+7) = carry p ((B+1)-(j+7))
      rw [hmid]

#print axioms growing_nine_entry_alternate_tail_central_one_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne
