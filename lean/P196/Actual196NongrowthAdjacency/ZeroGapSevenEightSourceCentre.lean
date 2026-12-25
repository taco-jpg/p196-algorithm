import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine

/-!
The odd emitted centre in the seven/eight family forces a complete-value
residue in the SAME source history. The original first-exit witness and
all parent clauses are retained. No actual-196 occurrence is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre

open DecimalDigits FoldedDecimal
open ZeroGapFourMarkerNextSevenEight ZeroGapSevenEightNextNine
open ZeroGapSevenEightNineStrip ZeroGapSevenEightSourceEntranceLift
open ZeroGapSevenEightGrowthNineStrip

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem next_value_mod_nine
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    value (nextColumns q L) (nextWidth q L) % 9 = (2*value q L)%9 := by
  obtain ⟨n, d, _, hcan, hrep⟩ :=
    valid_word_realizable q L ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨d1, hcan1, hrep1⟩ := representation_next n d q L hcan hrep
  have hstep0 := step_eq_word_value n d q L hcan hrep
  have hstep1 := step_eq_word_value (Lychrel196.step n) d1
    (nextColumns q L) (nextWidth q L) hcan1 hrep1
  have hmod := Lychrel196.step_mod9 (Lychrel196.step n)
  rw [hstep1, hstep0] at hmod
  exact hmod

private theorem residue_three_halves_six (Q G : Nat)
    (hG : G%9 = 3) (hnext : G%9 = (2*Q)%9) : Q%9 = 6 := by
  omega

private theorem entrance_seed_shape
    (F A B G V p t r D R : Nat)
    (hs : SourceEntranceSupport F A B G V p t r D R) :
    G = F+4 := by
  rcases hs.2.2 with hseven | height
  · simpa only [hseven.1] using hseven.2.2.2.1
  · simpa only [height.1] using height.2.2.2.1

private theorem seed_residue_cases (F : Nat) (hF : F = 7 ∨ F = 8) :
    F-5 = 2 ∨ F-5 = 3 := by
  omega

private theorem seed_residue_value (F G : Nat)
    (hF : F = 7 ∨ F = 8) (hG : G = F+4) :
    G = (F-5)+9 := by
  omega

private theorem source_prefix_geometry (L j : Nat)
    (hj0 : 6 ≤ j) (hj : j < L-4) : 4 ≤ j ∧ 4 ≤ L := by
  omega

private theorem odd_source_geometry (L W N j v : Nat)
    (hW : W = L+1) (hN : N = L+2)
    (huv : j+2 < v) (hcentre : N = 2*v+1) :
    W = 2*v ∧ v ≤ W ∧ j+1 ≤ v ∧ 1 ≤ j+2 := by
  omega

private theorem seed_index (j : Nat) : j+2-1 = j+1 := by
  omega

private theorem last_phase_index (j v : Nat) :
    v-1-(j+1) = v-j-2 := by
  omega

private theorem odd_centre_branch (F V d : Nat)
    (hF : F = 7 ∨ F = 8) (hV : V = 10 ∨ V = 12 ∨ V = 18)
    (he : V = 2*(if d%2 = 0 then F-5 else 9-(F-5))) :
    F = 8 ∧ V = 12 ∧ d%2 = 1 := by
  by_cases hd : d%2 = 0
  · simp only [if_pos hd] at he
    rcases hF with hF | hF <;> omega
  · simp only [if_neg hd] at he
    rcases hF with hF | hF <;> omega

private theorem tail_even (j v : Nat)
    (huv : j+2 < v) (hphase : (v-j-2)%2 = 1) :
    (v-j-1)%2 = 0 := by
  omega

private theorem residue_of_carry_correction (G c d : Nat)
    (h : G = (if d%2 = 0 then 3 else 6)+9*c) :
    G%9 = (if d%2 = 0 then 3 else 6) := by
  by_cases hd : d%2 = 0
  · simp only [if_pos hd] at h ⊢
    omega
  · simp only [if_neg hd] at h ⊢
    omega

private theorem mod_nine_six_dvd_three (n : Nat) (h : n%9 = 6) : 3 ∣ n := by
  apply Nat.dvd_of_mod_eq_zero
  omega

private theorem source_exit_bound (L N v : Nat)
    (hN : N = L+2) (hv : 2*v < N) (hne : N ≠ 2*v+1) :
    2*v ≤ L := by
  omega

/-- At the SAME supplied odd emitted centre, the seven/eight source
history has the exact eight/twelve branch, odd strip phase, and complete
growth/source residues. The first-exit selection is left to the caller. -/
theorem physical_seven_eight_source_odd_centre
    (q : Nat → Nat) (L j v : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) →
    e (j+2) = 9 →
    j+2 < v →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    NineStripTransfer e N (j+2) v →
    N = 2*v+1 →
    e (j+1) = 8 ∧ e v = 12 ∧ (v-j-2)%2 = 1 ∧
      value g W % 9 = 3 ∧ value q L % 9 = 6 := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  change carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) → e (j+2) = 9 → j+2 < v →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    NineStripTransfer e N (j+2) v → N = 2*v+1 → _
  intro hc0 hc1 hc2 hsmall hF78 h9 huv hstrip htransfer hcentre
  obtain ⟨hcq, hW, hcg, hN, _, _, _, _, hsource⟩ :=
    ZeroGapSevenEightSourceEntranceLift.physical_four_marker_seven_eight_source_entrance
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hF78 h9
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  have haG : Admissible W g := NormalizationBridge.admissible_next q L ha
  have haE : Admissible N e := NormalizationBridge.admissible_next g W haG
  obtain ⟨hWeven, hvW, hcut, hu1⟩ :=
    odd_source_geometry L W N j v hW hN huv hcentre
  have hGshape : g (j+1) = e (j+1)+4 :=
    entrance_seed_shape (e (j+1)) (q (j+1)) (q (j+2))
      (g (j+1)) (g (j+2)) (carry q (j+2)) (carry q (j+3))
      (carry q (L-(j+2))) (carry g (j+3)) (carry g (W-(j+2))) hsource
  have hr : e (j+1)-5 = 2 ∨ e (j+1)-5 = 3 :=
    seed_residue_cases (e (j+1)) hF78
  have hseed0 : g (j+1) = (e (j+1)-5)+9 :=
    seed_residue_value (e (j+1)) (g (j+1)) hF78 hGshape
  have hseed : g (j+2-1) = (e (j+1)-5)+9 := by
    simpa only [seed_index j] using hseed0
  have hgStrip := physical_seven_eight_growth_nine_strip
    g W (j+2) v (e (j+1)-5) haG hcg hu1 huv hvW hr hseed hstrip
  have hcentreValue := physical_seven_eight_growth_nine_even_centre
    g W (j+2) v (e (j+1)-5) haG hcg hu1 huv hvW hr hseed hstrip hWeven
  have hp := htransfer.1 v (Nat.le_of_lt huv) (Nat.le_refl v)
  have hodd :=
    ZeroGapSevenEightNineCentreExit.physical_seven_eight_nine_odd_centre_exit_cases
      e N v haE hc0 hc1 hc2 hsmall hp.1 hp.2.1 hp.2.2.1 hcentre
  have hcentreValue' : e v =
      2*(if (v-j-2)%2 = 0 then e (j+1)-5 else 9-(e (j+1)-5)) := by
    simpa only [growthStripResidue, seed_index j, last_phase_index j v]
      using hcentreValue
  obtain ⟨hF8, hv12, hphase⟩ :=
    odd_centre_branch (e (j+1)) (e v) (v-j-2) hF78 hodd.1 hcentreValue'
  have htailEven : (v-j-1)%2 = 0 := tail_even j v huv hphase
  have hgProfile : ∀ i, j+1 ≤ i → i < v →
      g i % 9 = (if (i-(j+1))%2 = 0 then 3 else 6) := by
    intro i hlo hi
    have hlo' : j+2-1 ≤ i := by simpa only [seed_index j] using hlo
    have hrow := (hgStrip.1 i hlo' hi).1
    have hrow' : g i =
        (if (i-(j+1))%2 = 0 then 3 else 6)+9*carry g (i+1) := by
      simpa only [growthStripResidue, seed_index j, hF8] using hrow
    exact residue_of_carry_correction (g i) (carry g (i+1)) (i-(j+1)) hrow'
  obtain ⟨hj4, hL4⟩ := source_prefix_geometry L j hj0 hj
  obtain ⟨qports, gpre, gj⟩ := ZeroGapMarkerOutput.first_marker_output_strip
    q L j ha h0 h1 h2 h3 hj4 hj hx hpre
  have qhigh4 : carry q (L-4) = 0 :=
    (qports 4 (Nat.le_refl 4) hj4).2
  obtain ⟨_, _, hg0, hg1, hg2, hg3raw⟩ :=
    ZeroGapCarryCompletion.source_prefix_output q L ha hL4 h0 h1 h2 h3
  have hg3 : g 3 = 0 := hg3raw.trans qhigh4
  have hgj : g j = 14 := by simpa only [hfour] using gj
  have hsym : ∀ i, i < 2*v → g i = g (2*v-1-i) := by
    simpa only [hWeven] using haG.2.2.2.1
  have hgValue : value g W % 9 = 3 := by
    have hfull :=
      ZeroGapSevenEightGrowthCentreModNine.growth_three_six_profile_mod_nine
        g j v hj4 hcut hsym hg0 hg1 hg2 hg3 gpre hgj htailEven hgProfile
    simpa only [hWeven] using hfull
  have hqValue : value q L % 9 = 6 :=
    residue_three_halves_six (value q L) (value g W) hgValue
      (next_value_mod_nine q L ha)
  exact ⟨hF8, hv12, hphase, hgValue, hqValue⟩

/-- Retain the complete parent first-exit witness and source-entrance
support; append the odd-centre profile at that SAME witness. -/
theorem physical_four_marker_seven_eight_source_centre
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) →
    e (j+2) = 9 →
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ N = L+2 ∧
    NextSevenEightSupport (e (j+1))
      (carry e (j+2))
      (carry (nextColumns e N) (j+2))
      (carry (nextColumns (nextColumns e N) N) (j+2))
      (carry e (N-(j+2)))
      (carry (nextColumns e N) (N-(j+2)))
      (carry (nextColumns (nextColumns e N) N) (N-(j+2)))
      (nextColumns e N (j+1))
      (nextColumns (nextColumns e N) N (j+1))
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)) ∧
    NextNineTransfer e N (j+2) ∧
    carry (nextColumns (nextColumns e N) N) (j+2) = 1 ∧
    (carry (nextColumns e N) (N-(j+2)) = 1 → e (j+1) = 7) ∧
    ∃ v, j+2 < v ∧ 2*v < N ∧ e v ≠ 9 ∧
      (∀ i, j+2 ≤ i → i < v → e i = 9) ∧
      NineStripTransfer e N (j+2) v ∧
      (carry (nextColumns e N) (N-(j+2)) = 0 →
        e v = 10 ∨ e v = 12 ∨ e v = 13 ∨ e v = 14) ∧
      (carry (nextColumns e N) (N-(j+2)) = 1 →
        e v = 14 ∨ e v = 15 ∨ e v = 17 ∨ e v = 18) ∧
      SourceEntranceSupport (e (j+1)) (q (j+1)) (q (j+2))
        (g (j+1)) (g (j+2))
        (carry q (j+2)) (carry q (j+3)) (carry q (L-(j+2)))
        (carry g (j+3)) (carry g (W-(j+2))) ∧
      (N = 2*v+1 →
        e (j+1) = 8 ∧ e v = 12 ∧ (v-j-2)%2 = 1 ∧
          value g W % 9 = 3 ∧ value q L % 9 = 6) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  change carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) → e (j+2) = 9 → _
  intro hc0 hc1 hc2 hsmall hF78 h9
  obtain ⟨hcq, hW, hcg, hN, h78, hnextNine, hk1, htransient,
      v, huv, hv, hne, hstrip, htransfer, hex0, hex1⟩ :=
    ZeroGapSevenEightNineCentreExit.physical_four_marker_seven_eight_nine_centre_exit
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hF78 h9
  obtain ⟨_, _, _, _, _, _, _, _, hsource⟩ :=
    ZeroGapSevenEightSourceEntranceLift.physical_four_marker_seven_eight_source_entrance
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hF78 h9
  refine ⟨hcq, hW, hcg, hN, h78, hnextNine, hk1, htransient,
    v, huv, hv, hne, hstrip, htransfer, hex0, hex1, hsource, ?_⟩
  intro hcentre
  exact physical_seven_eight_source_odd_centre q L j v ha
    h0 h1 h2 h3 hj0 hj hx hpre hfour
    hc0 hc1 hc2 hsmall hF78 h9 huv hstrip htransfer hcentre

/-- An explicit complete-source nondivisibility premise excludes only
the odd emitted-centre equality. All prior witness facts are retained. -/
theorem physical_four_marker_seven_eight_source_centre_bound
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) (hnot3 : ¬ 3 ∣ value q L) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) →
    e (j+2) = 9 →
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ N = L+2 ∧
    NextSevenEightSupport (e (j+1))
      (carry e (j+2))
      (carry (nextColumns e N) (j+2))
      (carry (nextColumns (nextColumns e N) N) (j+2))
      (carry e (N-(j+2)))
      (carry (nextColumns e N) (N-(j+2)))
      (carry (nextColumns (nextColumns e N) N) (N-(j+2)))
      (nextColumns e N (j+1))
      (nextColumns (nextColumns e N) N (j+1))
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)) ∧
    NextNineTransfer e N (j+2) ∧
    carry (nextColumns (nextColumns e N) N) (j+2) = 1 ∧
    (carry (nextColumns e N) (N-(j+2)) = 1 → e (j+1) = 7) ∧
    ∃ v, j+2 < v ∧ 2*v < N ∧ e v ≠ 9 ∧
      (∀ i, j+2 ≤ i → i < v → e i = 9) ∧
      NineStripTransfer e N (j+2) v ∧
      (carry (nextColumns e N) (N-(j+2)) = 0 →
        e v = 10 ∨ e v = 12 ∨ e v = 13 ∨ e v = 14) ∧
      (carry (nextColumns e N) (N-(j+2)) = 1 →
        e v = 14 ∨ e v = 15 ∨ e v = 17 ∨ e v = 18) ∧
      SourceEntranceSupport (e (j+1)) (q (j+1)) (q (j+2))
        (g (j+1)) (g (j+2))
        (carry q (j+2)) (carry q (j+3)) (carry q (L-(j+2)))
        (carry g (j+3)) (carry g (W-(j+2))) ∧
      (N = 2*v+1 →
        e (j+1) = 8 ∧ e v = 12 ∧ (v-j-2)%2 = 1 ∧
          value g W % 9 = 3 ∧ value q L % 9 = 6) ∧
      2*v ≤ L := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  change carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) → e (j+2) = 9 → _
  intro hc0 hc1 hc2 hsmall hF78 h9
  obtain ⟨hcq, hW, hcg, hN, h78, hnextNine, hk1, htransient,
      v, huv, hv, hne, hstrip, htransfer, hex0, hex1, hsource, hprofile⟩ :=
    physical_four_marker_seven_eight_source_centre
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hF78 h9
  change N = L+2 at hN
  have hnotCentre : N ≠ 2*v+1 := by
    intro hcentre
    exact hnot3 (mod_nine_six_dvd_three (value q L)
      (hprofile hcentre).2.2.2.2)
  have hbound : 2*v ≤ L := source_exit_bound L N v hN hv hnotCentre
  exact ⟨hcq, hW, hcg, hN, h78, hnextNine, hk1, htransient,
    v, huv, hv, hne, hstrip, htransfer, hex0, hex1, hsource, hprofile, hbound⟩

#print axioms physical_seven_eight_source_odd_centre
#print axioms physical_four_marker_seven_eight_source_centre
#print axioms physical_four_marker_seven_eight_source_centre_bound

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre
