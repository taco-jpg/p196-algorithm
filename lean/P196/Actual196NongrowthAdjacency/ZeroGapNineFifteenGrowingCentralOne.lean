import Lean
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive

/-!
SOURCE_ONLY_NATIVE_PENDING.

The necessary growing-pair declarations are copied from the accepted
four-eight-seven-five source as ordinary definitions and proofs.
This repairs the rejected private-declaration adapter. The alternate
suffix certificates and full physical theorem are unchanged.
No earlier or later row is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/- The following declaration bodies are the necessary ordinary closure
of the accepted growing-pair source. Only visibility changes. -/
structure PairState where
  previous : Nat
  bLow : Nat
  bHigh : Nat
  pLow : Nat
  pHigh : Nat
  deriving DecidableEq, Repr

def actualPair (b p : Nat → Nat) (L i : Nat) : PairState :=
  ⟨b (i-1), carry b i, carry b (L-i), carry p i, carry p ((L+1)-i)⟩

private def pairP (s : PairState) (x : Nat) : Nat :=
  (x+s.bLow)%10+(s.previous+s.bHigh)%10

private def nextPair (s : PairState) (x bn pn : Nat) : PairState :=
  ⟨x, (x+s.bLow)/10, bn, (pairP s x+s.pLow)/10, pn⟩

private def ValidPair (out : Nat) (s : PairState) (x bn pn : Nat) : Prop :=
  s.bHigh = (x+bn)/10 ∧ s.pHigh = (pairP s x+pn)/10 ∧
    (pairP s x+s.pLow)%10+(pairP s x+pn)%10 = out

private instance validPairDecidable (out : Nat) (s : PairState) (x bn pn : Nat) :
    Decidable (ValidPair out s x bn pn) := by
  unfold ValidPair
  infer_instance

def pairNine : List PairState := [
  ⟨14, 1, 0, 0, 0⟩,
  ⟨14, 1, 1, 0, 0⟩,
  ⟨9, 0, 1, 1, 0⟩,
  ⟨9, 1, 0, 0, 1⟩,
  ⟨4, 0, 0, 1, 1⟩,
  ⟨4, 0, 1, 1, 1⟩
]

def pairAfterFour : List PairState := [
  ⟨11, 1, 0, 0, 1⟩,
  ⟨11, 1, 1, 0, 1⟩,
  ⟨2, 0, 0, 1, 0⟩,
  ⟨2, 0, 1, 1, 0⟩,
  ⟨7, 0, 0, 1, 1⟩,
  ⟨7, 0, 1, 1, 1⟩,
  ⟨16, 1, 0, 1, 1⟩,
  ⟨16, 1, 1, 1, 1⟩
]

def pairAfterEight : List PairState := [
  ⟨1, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 1⟩,
  ⟨10, 1, 0, 0, 1⟩,
  ⟨10, 1, 1, 0, 1⟩,
  ⟨6, 0, 0, 1, 1⟩,
  ⟨6, 0, 1, 1, 1⟩,
  ⟨15, 1, 0, 1, 1⟩,
  ⟨15, 1, 1, 1, 1⟩
]

def pairCheck (source target : List PairState) (out : Nat) : Bool :=
  source.all fun s => (List.range 19).all fun x =>
    (List.range 2).all fun bn => (List.range 2).all fun pn =>
      decide (ValidPair out s x bn pn → nextPair s x bn pn ∈ target)

theorem pair_nine : pairCheck pairNine pairNine 9 = true := by decide

theorem pair_four : pairCheck pairNine pairAfterFour 4 = true := by decide

theorem pair_eight : pairCheck pairAfterFour pairAfterEight 8 = true := by decide

private theorem pair_checked_transfer
    (source target : List PairState) (out : Nat)
    (hcheck : pairCheck source target out = true)
    (s : PairState) (x bn pn : Nat) (hs : s ∈ source)
    (hx : x ≤ 18) (hbn : bn ≤ 1) (hpn : pn ≤ 1) :
    ValidPair out s x bn pn → nextPair s x bn pn ∈ target := by
  have ht := hcheck
  simp only [pairCheck, List.all_eq_true] at ht
  exact of_decide_eq_true
    (ht s hs x (List.mem_range.mpr (by omega))
      bn (List.mem_range.mpr (by omega)) pn (List.mem_range.mpr (by omega)))

private theorem growing_interior_emission
    (r : Nat → Nat) (L i : Nat) (hr : Admissible L r)
    (hi0 : 1 ≤ i) (hi : i < L) (hc : carry r L = 1) :
    nextColumns r L i =
      (r i+carry r i)%10+(r (i-1)+carry r (L-i))%10 := by
  have hidx : L-i < L := by omega
  have hiSym : L-1-(i-1) = L-i := by omega
  have hsym : r (L-i) = r (i-1) := by
    rw [← hiSym]
    exact (hr.2.2.2.1 (i-1) (by omega)).symm
  simpa only [extended, if_pos hidx, output, hsym] using
    folded_emission_overflow r L i hi hc

theorem pair_physical_transfer
    (b p : Nat → Nat) (L : Nat) (hb : Admissible L b) (hp : Admissible (L+1) p)
    (hbG : carry b L = 1) (hpNG : carry p (L+1) = 0)
    (hbp : ∀ j, j < (L+1) → nextColumns b L j = p j)
    (i : Nat) (hi0 : 1 ≤ i) (hi : i < L)
    (source target : List PairState) (out : Nat)
    (hcheck : pairCheck source target out = true)
    (hs : actualPair b p L i ∈ source)
    (hout : nextColumns p (L+1) i = out) :
    actualPair b p L (i+1) ∈ target := by
  let s := actualPair b p L i
  let bn := carry b (L-(i+1))
  let pn := carry p ((L+1)-(i+1))
  have hi48 : i < (L+1) := by omega
  have hbi : L-1-i = L-(i+1) := by omega
  have hpi : (L+1)-1-i = (L+1)-(i+1) := by omega
  have hP : p i = pairP s (b i) := by
    exact (hbp i hi48).symm.trans (growing_interior_emission b L i hb hi0 hi hbG)
  have hBH : s.bHigh = (b i+bn)/10 := by
    simpa only [s, actualPair, bn, hbi] using
      (folded_carry_transition b L i hi hb.2.2.2.1).2
  have hPH : s.pHigh = (pairP s (b i)+pn)/10 := by
    change carry p ((L+1)-i) = (pairP s (b i)+carry p ((L+1)-(i+1)))/10
    rw [← hP]
    simpa only [hpi] using (folded_carry_transition p (L+1) i hi48 hp.2.2.2.1).2
  have hOut : nextColumns p (L+1) i =
      (pairP s (b i)+s.pLow)%10+(pairP s (b i)+pn)%10 := by
    change nextColumns p (L+1) i =
      (pairP s (b i)+carry p i)%10+(pairP s (b i)+carry p ((L+1)-(i+1)))%10
    rw [← hP]
    simpa only [hpi] using
      folded_emission_no_overflow p (L+1) i hi48 hp.2.2.2.1 hpNG
  have hn : nextPair s (b i) bn pn = actualPair b p L (i+1) := by
    change
      (⟨b i, (b i+carry b i)/10, bn, (pairP s (b i)+carry p i)/10, pn⟩ :
        PairState) =
      ⟨b ((i+1)-1), carry b (i+1), bn, carry p (i+1), pn⟩
    rw [Nat.add_sub_cancel,
      (folded_carry_transition b L i hi hb.2.2.2.1).1,
      (folded_carry_transition p (L+1) i hi48 hp.2.2.2.1).1, hP]
  rw [← hn]
  exact pair_checked_transfer source target out hcheck s (b i) bn pn hs
    (hb.2.2.1 i hi)
    (carry_bounded b L hb.2.2.1 _ (by omega))
    (carry_bounded p (L+1) hp.2.2.1 _ (by omega))
    ⟨hBH, hPH, hOut.symm.trans hout⟩

theorem pair_initial
    (b p : Nat → Nat) (L : Nat) (hbG : carry b L = 1) (hpNine : p 1 = 9)
    (hentry : NineNineTenNineNongrowthEntry p (L+1))
    (hsupport : SecondPredecessorSupport b L p (L+1)) :
    actualPair b p L 4 ∈ pairNine := by
  rcases hentry with ⟨_, _, _, _, _, _, hpHigh, hpCases⟩
  have hpCuts : (p 3 = 4 ∧ carry p 4 = 0) ∨ (p 3 = 9 ∧ carry p 4 = 1) := by
    rcases hpCases with ⟨_, _, _, _, hlast⟩ | ⟨hpFourteen, _⟩
    · exact hlast
    · omega
  rcases hsupport with hng | hg
  · have hc := hng.1
    omega
  · rcases hg with ⟨_, _, _, _, hcases⟩
    rcases hcases with ⟨hp3, hprofile, hbit⟩ | ⟨hp3, hprofile⟩
    · have hpLow : carry p 4 = 0 := by
        rcases hpCuts with ⟨_, hl⟩ | ⟨he, _⟩
        · exact hl
        · omega
      rcases hprofile with ⟨_, _, _, hb3, _, _, _, hbLow, _, _, _, _⟩
      have hh : carry b (L-4) = 0 ∨ carry b (L-4) = 1 := by omega
      rcases hh with hbHigh | hbHigh
      · simpa only [actualPair, hb3, hbLow, hbHigh, hpLow, hpHigh] using
          (by decide : (⟨14,1,0,0,0⟩ : PairState) ∈ pairNine)
      · simpa only [actualPair, hb3, hbLow, hbHigh, hpLow, hpHigh] using
          (by decide : (⟨14,1,1,0,0⟩ : PairState) ∈ pairNine)
    · have hpLow : carry p 4 = 1 := by
        rcases hpCuts with ⟨he, _⟩ | ⟨_, hl⟩
        · omega
        · exact hl
      rcases hprofile with ⟨_, _, _, hb3, _, _, _, hbLow, _, _, _, hbHigh⟩
      simpa only [actualPair, hb3, hbLow, hbHigh, hpLow, hpHigh] using
        (by decide : (⟨9,0,1,1,0⟩ : PairState) ∈ pairNine)

def afterSeventeen : List PairState := [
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

theorem eight_sixteen_reject :
    pairCheck pairAfterEight [] 16 = true := by decide

theorem seventeen_entry :
    pairCheck pairAfterFour afterSeventeen 17 = true := by decide

theorem seventeen_seven_reject :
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
