import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix
import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion

/-!
The F8 seventh-boundary suffix belongs to the literal successor of p.
The supplied first exit is identified with the accepted suffix witness before
the same three-row history is passed to the minimum-gap obstruction.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift
open P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem first_exit_eq
    (e : Nat → Nat) (j u v : Nat)
    (hu : j+2 < u) (hne : e u ≠ 9)
    (hstripU : ∀ i, j+2 ≤ i → i < u → e i = 9)
    (hv : v = j+7)
    (hstripV : ∀ i, j+2 ≤ i → i < v → e i = 9)
    (hE : e v = 10) : u = v := by
  have hv0 : j+2 ≤ v := by omega
  rcases Nat.lt_trichotomy u v with hlt | heq | hgt
  · exact False.elim (hne (hstripV u (Nat.le_of_lt hu) hlt))
  · exact heq
  · have hbad : (10 : Nat) = 9 := hE.symm.trans (hstripU v hv0 hgt)
    exact False.elim ((by decide : (10 : Nat) ≠ 9) hbad)

private theorem half_width_bound (V v : Nat) (hV : V = 2*v) :
    v ≤ V := by
  omega

private theorem last_suffix_cases (x c : Nat)
    (hc : c ≤ 1) (hx : x = 2+9*c) : x = 2 ∨ x = 11 := by
  omega

theorem growth_two_nongrowth_f8_minimum_gap_impossible
    (q r p : Nat → Nat) (L W V j v : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (hrprofile : PrefixCarryProfile r W 2 7 7 7 0 0 0 0 0 0 0 0)
    (hpLow4 : carry p 4 = 1) (hpHigh4 : carry p (V-4) = 0)
    (h0 : nextColumns p V 0 = 9) (h1 : nextColumns p V 1 = 9)
    (h2 : nextColumns p V 2 = 10) (h3 : nextColumns p V 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < V-4) (hx : nextColumns p V j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → nextColumns p V i = 9)
    (hfour : nextColumns p V j = 4)
    (hVcentre : V = 2*v) (hgap : v = j+7) :
    let T := nextColumns p V
    let g := nextColumns T V
    let X := nextWidth T V
    let e := nextColumns g X
    let N := nextWidth g X
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 8 →
    e (j+2) = 9 →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    e v = 10 → False := by
  dsimp only
  let T := nextColumns p V
  let g := nextColumns T V
  let X := nextWidth T V
  let e := nextColumns g X
  let N := nextWidth g X
  change carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 8 → e (j+2) = 9 →
    (∀ i, j+2 ≤ i → i < v → e i = 9) → e v = 10 → False
  intro hc0 hc1 hc2 hsmall hF h9 hstrip hE
  have htargetWidth : nextWidth p V = V := by
    simp only [nextWidth, hpNG, if_pos]
  have hT : Admissible V T := by
    simpa only [htargetWidth] using
      (NormalizationBridge.admissible_next p V hp)
  obtain ⟨_, _, _, _, _, _, _, _,
      u, hu, _, hune, hstripU, _, _, _, hentrance, _, _, _, hsuffixU⟩ :=
    physical_four_marker_f8_seventh_boundary_suffix
      T V j hT h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall (Or.inr hF) h9
  have huv : u = v :=
    first_exit_eq e j u v hu hune hstripU hgap hstrip hE
  have hchosen :
      V = 2*v → v = j+7 → e (j+1) = 8 → e v = 10 →
        SeventhBoundarySourceSuffix T j v := by
    simpa only [huv] using hsuffixU
  obtain ⟨_, hs3, hs4, hs5, hs6⟩ :=
    hchosen hVcentre hgap hF hE
  have hneighbours :
      (T (j+1) = 8 ∨ T (j+1) = 17) ∧
      (T (j+2) = 7 ∨ T (j+2) = 16) := by
    rcases hentrance with ⟨_, _, hseven | height⟩
    · have hbad : (8 : Nat) = 7 := hF.symm.trans hseven.1
      exact False.elim ((by decide : (8 : Nat) ≠ 7) hbad)
    · obtain ⟨_, _, hA, _, _, _, _, hB⟩ := height
      exact ⟨hA, hB⟩
  have hcv : carry T v ≤ 1 :=
    carry_bounded T V hT.2.2.1 v (half_width_bound V v hVcentre)
  have hs6cases : T (j+6) = 2 ∨ T (j+6) = 11 :=
    last_suffix_cases (T (j+6)) (carry T v) hcv hs6
  have hWV : W = V := by
    simpa only [nextWidth, hrNG, if_pos] using hV
  have hwidth : W = 2*j+14 := by
    calc
      W = V := hWV
      _ = 2*v := hVcentre
      _ = 2*j+14 := by rw [hgap, Nat.mul_add]
  exact growth_two_nongrowth_minimum_gap_impossible
    q r p L W V j hq hr hp hqG hrNG hpNG hW hqr hV hrp
    hrprofile hpLow4 hpHigh4
    (Nat.le_trans (by decide : 5 ≤ 6) hj0) hwidth hpre hfour
    hneighbours.1 hneighbours.2 hs3 hs4 hs5 hs6cases

#print axioms growth_two_nongrowth_f8_minimum_gap_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion
