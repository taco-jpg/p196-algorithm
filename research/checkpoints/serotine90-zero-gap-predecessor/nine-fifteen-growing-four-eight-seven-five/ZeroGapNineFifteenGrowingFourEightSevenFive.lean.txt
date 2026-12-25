import P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor

/-!
SOURCE_ONLY_NATIVE_PENDING.
Uniform interior obstruction for a growing predecessor of a nongrowing
coefficient-nine entry. The SAME physical row emits a nine strip followed
by4,8,7,5. All source widths and marker positions remain arbitrary.
The alternate17/16 suffix and actual196 reachability are not excluded.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private structure PairState where
  previous : Nat
  bLow : Nat
  bHigh : Nat
  pLow : Nat
  pHigh : Nat
  deriving DecidableEq, Repr

private def actualPair (b p : Nat → Nat) (L i : Nat) : PairState :=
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

private def pairNine : List PairState := [
  ⟨14, 1, 0, 0, 0⟩,
  ⟨14, 1, 1, 0, 0⟩,
  ⟨9, 0, 1, 1, 0⟩,
  ⟨9, 1, 0, 0, 1⟩,
  ⟨4, 0, 0, 1, 1⟩,
  ⟨4, 0, 1, 1, 1⟩
]

private def pairAfterFour : List PairState := [
  ⟨11, 1, 0, 0, 1⟩,
  ⟨11, 1, 1, 0, 1⟩,
  ⟨2, 0, 0, 1, 0⟩,
  ⟨2, 0, 1, 1, 0⟩,
  ⟨7, 0, 0, 1, 1⟩,
  ⟨7, 0, 1, 1, 1⟩,
  ⟨16, 1, 0, 1, 1⟩,
  ⟨16, 1, 1, 1, 1⟩
]

private def pairAfterEight : List PairState := [
  ⟨1, 0, 0, 0, 1⟩,
  ⟨1, 0, 1, 0, 1⟩,
  ⟨10, 1, 0, 0, 1⟩,
  ⟨10, 1, 1, 0, 1⟩,
  ⟨6, 0, 0, 1, 1⟩,
  ⟨6, 0, 1, 1, 1⟩,
  ⟨15, 1, 0, 1, 1⟩,
  ⟨15, 1, 1, 1, 1⟩
]

private def pairAfterSeven : List PairState := [
  ⟨7, 0, 0, 1, 0⟩,
  ⟨7, 0, 1, 1, 0⟩,
  ⟨16, 1, 0, 1, 0⟩,
  ⟨16, 1, 1, 1, 0⟩
]

private def pairCheck (source target : List PairState) (out : Nat) : Bool :=
  source.all fun s => (List.range 19).all fun x =>
    (List.range 2).all fun bn => (List.range 2).all fun pn =>
      decide (ValidPair out s x bn pn → nextPair s x bn pn ∈ target)

private theorem pair_nine : pairCheck pairNine pairNine 9 = true := by decide
private theorem pair_four : pairCheck pairNine pairAfterFour 4 = true := by decide
private theorem pair_eight : pairCheck pairAfterFour pairAfterEight 8 = true := by decide
private theorem pair_seven : pairCheck pairAfterEight pairAfterSeven 7 = true := by decide
private theorem pair_five : pairCheck pairAfterSeven [] 5 = true := by decide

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

private theorem pair_physical_transfer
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

private theorem pair_initial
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

/-- A growing predecessor cannot support this complete interior four-cell
suffix after the same coefficient-nine nongrowth entry and nine strip.
No fixed target word, parity, central location or fixed marker is assumed. -/
theorem growing_nine_entry_four_eight_seven_five_impossible
    (b p : Nat → Nat) (L j : Nat)
    (hb : Admissible L b)
    (hj : 4 ≤ j) (hroom : j+3 < L)
    (hbG : carry b L = 1) (hpNG : carry p (L+1) = 0)
    (hbp : ∀ i, i < L+1 → nextColumns b L i = p i)
    (hpNine : p 1 = 9)
    (h0 : nextColumns p (L+1) 0 = 9)
    (h1 : nextColumns p (L+1) 1 = 9)
    (h2 : nextColumns p (L+1) 2 = 10)
    (hNine : ∀ i, 3 ≤ i → i < j → nextColumns p (L+1) i = 9)
    (hFour : nextColumns p (L+1) j = 4)
    (hEight : nextColumns p (L+1) (j+1) = 8)
    (hSeven : nextColumns p (L+1) (j+2) = 7)
    (hFive : nextColumns p (L+1) (j+3) = 5) : False := by
  have hw : nextWidth b L = L+1 := by
    simp only [nextWidth, hbG, Nat.one_ne_zero, if_false]
  obtain ⟨hp, hentry, hsupport⟩ :=
    nine_nine_ten_nine_two_predecessor_structure b p L (L+1)
      hb (by omega) hw hbp hpNG h0 h1 h2
      (hNine 3 (by decide) (by omega))
  have hstart := pair_initial b p L hbG hpNine hentry hsupport
  have reach : ∀ n, n+4 ≤ j → actualPair b p L (n+4) ∈ pairNine := by
    intro n
    induction n with
    | zero => intro _; exact hstart
    | succ n ih =>
      intro hn
      have hs := ih (by omega)
      have ht := pair_physical_transfer b p L hb hp hbG hpNG hbp
        (n+4) (by omega) (by omega) pairNine pairNine 9 pair_nine hs
        (hNine (n+4) (by omega) (by omega))
      change actualPair b p L ((n+1)+4) ∈ pairNine
      have hiEq : (n+1)+4 = (n+4)+1 := by omega
      rw [hiEq]
      exact ht
  have hAt : actualPair b p L j ∈ pairNine := by
    have h := reach (j-4) (by omega)
    have hiEq : j-4+4 = j := by omega
    simpa only [hiEq] using h
  have hAfterFour := pair_physical_transfer b p L hb hp hbG hpNG hbp
    j (by omega) (by omega) pairNine pairAfterFour 4 pair_four hAt hFour
  have hAfterEight := pair_physical_transfer b p L hb hp hbG hpNG hbp
    (j+1) (by omega) (by omega) pairAfterFour pairAfterEight 8 pair_eight
    hAfterFour hEight
  have hAfterSeven := pair_physical_transfer b p L hb hp hbG hpNG hbp
    (j+2) (by omega) (by omega) pairAfterEight pairAfterSeven 7 pair_seven
    hAfterEight hSeven
  have hEmpty := pair_physical_transfer b p L hb hp hbG hpNG hbp
    (j+3) (by omega) hroom pairAfterSeven [] 5 pair_five hAfterSeven hFive
  simpa using hEmpty

/-- With arbitrary predecessor width and the full successor join, the
same interior suffix forces that predecessor to be nongrowing. -/
theorem nine_entry_four_eight_seven_five_predecessor_nongrowth
    (b p : Nat → Nat) (B W j : Nat)
    (hb : Admissible B b)
    (hj : 4 ≤ j) (hroom : j+3 < B)
    (hw : nextWidth b B = W)
    (hbp : ∀ i, i < W → nextColumns b B i = p i)
    (hpNG : carry p W = 0) (hpNine : p 1 = 9)
    (h0 : nextColumns p W 0 = 9)
    (h1 : nextColumns p W 1 = 9)
    (h2 : nextColumns p W 2 = 10)
    (hNine : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)
    (hFour : nextColumns p W j = 4)
    (hEight : nextColumns p W (j+1) = 8)
    (hSeven : nextColumns p W (j+2) = 7)
    (hFive : nextColumns p W (j+3) = 5) : carry b B = 0 := by
  by_cases hz : carry b B = 0
  · exact hz
  · have hbit := carry_bounded b B hb.2.2.1 B (Nat.le_refl B)
    have hbG : carry b B = 1 := by omega
    have hW : W = B+1 := by
      simpa only [nextWidth, hbG, Nat.one_ne_zero, if_false] using hw.symm
    subst hW
    exact False.elim
      (growing_nine_entry_four_eight_seven_five_impossible b p B j hb
        hj hroom hbG hpNG hbp hpNine h0 h1 h2 hNine hFour hEight hSeven hFive)

#print axioms growing_nine_entry_four_eight_seven_five_impossible
#print axioms nine_entry_four_eight_seven_five_predecessor_nongrowth

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive
