import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

namespace P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment

open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
A conditional forward lemma on one genuine six-step folded trajectory.
The earlier three-step producer of the initial support {9,17,18} is
not imported or reproved. No palindrome, final four-step clock, or
membership in the ordinary 196 orbit is assumed or concluded here.
-/

private theorem high_cut (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    carry q (L - i) = (q i + carry q (L - (i + 1))) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have he : L - 1 - i = L - (i + 1) := by omega
  simpa only [he] using h

private theorem nongrowth_at (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 +
      (q i + carry q (L - (i + 1))) % 10 := by
  have h := folded_emission_no_overflow q L i hi ha.2.2.2.1 hc
  have he : L - 1 - i = L - (i + 1) := by omega
  simpa only [he] using h

private theorem growth_at_two (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hc : carry q L = 1) :
    nextColumns q L 2 =
      (q 2 + carry q 2) % 10 +
      (q 1 + carry q (L - 2)) % 10 := by
  have he := folded_emission_overflow q L 2 (by omega) hc
  have hd := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have heq : L - 1 - 1 = L - 2 := by omega
  have hd' : extended q L (L - 2) =
      (q 1 + carry q (L - 2)) % 10 := by
    simpa only [heq] using hd
  rw [hd'] at he
  exact he

private theorem nongrowth74_third (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hc : carry q L = 0)
    (h0 : q 0 = 7) (h1 : q 1 = 4)
    (hn1 : nextColumns q L 1 = 8)
    (h2 : q 2 = 9 ∨ q 2 = 17 ∨ q 2 = 18) :
    q 2 = 9 ∧ nextColumns q L 2 = 18 := by
  have hb2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hl1 : carry q 1 = 0 := by simp [carry, h0]
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have he1 : nextColumns q L 1 =
      (q 1 + carry q 1) % 10 + (q 1 + carry q (L - 2)) % 10 :=
    nongrowth_at q L 1 ha (by omega) hc
  rw [h1, hl1, hn1] at he1
  have hz2 : carry q (L - 2) = 0 := by omega
  have hh2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 :=
    high_cut q L 2 ha (by omega)
  have hq2 : q 2 = 9 := by omega
  have hz3 : carry q (L - 3) = 0 := by omega
  have he2 := nongrowth_at q L 2 ha (by omega) hc
  rw [hq2, hl2, hz3] at he2
  exact ⟨hq2, he2⟩

private theorem growth148_third (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hc : carry q L = 1)
    (h0 : q 0 = 14) (h1 : q 1 = 8) (h2 : q 2 = 18) :
    nextColumns q L 2 = 17 := by
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have hh2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 :=
    high_cut q L 2 ha (by omega)
  have hc2 : carry q (L - 2) = 1 := by omega
  have he2 := growth_at_two q L ha hL hc
  rw [h2, hl2, h1, hc2] at he2
  exact he2

private theorem nongrowth513_third (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hc : carry q L = 0)
    (h0 : q 0 = 5) (h1 : q 1 = 13) (h2 : q 2 = 17) :
    nextColumns q L 2 = 15 ∨ nextColumns q L 2 = 16 := by
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hl2 : carry q 2 = 1 := by simp [carry, h0, h1]
  have he2 : nextColumns q L 2 =
      (q 2 + carry q 2) % 10 + (q 2 + carry q (L - 3)) % 10 :=
    nongrowth_at q L 2 ha (by omega) hc
  rw [h2, hl2] at he2
  omega

private theorem growth117_third_link (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hc : carry q L = 1)
    (h0 : q 0 = 11) (h1 : q 1 = 7) (h2 : q 2 = 15 ∨ q 2 = 16) :
    nextColumns q L 2 + 2 = q 2 := by
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have hh2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 :=
    high_cut q L 2 ha (by omega)
  have hc2 : carry q (L - 2) = 1 := by omega
  have he2 := growth_at_two q L ha hL hc
  rw [hl2, h1, hc2] at he2
  omega

private theorem nongrowth29_third_bound (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hc : carry q L = 0)
    (h0 : q 0 = 2) (h1 : q 1 = 9) (h2lo : 13 ≤ q 2) (h2hi : q 2 ≤ 14) :
    nextColumns q L 2 + 19 ≤ 2 * q 2 := by
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have he2 : nextColumns q L 2 =
      (q 2 + carry q 2) % 10 + (q 2 + carry q (L - 3)) % 10 :=
    nongrowth_at q L 2 ha (by omega) hc
  rw [hl2] at he2
  omega

private theorem nongrowth59_to_outer11 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hc : carry q L = 0)
    (h0 : q 0 = 5) (h1 : q 1 = 9) (hn0 : nextColumns q L 0 = 11) :
    9 ≤ q 2 ∧ (q 2 = 9 → nextColumns q L 2 = 9) := by
  have hb1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have he0 := nongrowth_at q L 0 ha (by omega) hc
  change nextColumns q L 0 =
    (q 0 + 0) % 10 + (q 0 + carry q (L - 1)) % 10 at he0
  rw [h0, hn0] at he0
  have hc1 : carry q (L - 1) = 1 := by omega
  have hh1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 :=
    high_cut q L 1 ha (by omega)
  have hc2 : carry q (L - 2) = 1 := by omega
  have hh2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 :=
    high_cut q L 2 ha (by omega)
  have hq2 : 9 ≤ q 2 := by omega
  refine ⟨hq2, ?_⟩
  intro heq2
  have hc3 : carry q (L - 3) = 1 := by omega
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have he2 := nongrowth_at q L 2 ha (by omega) hc
  rw [heq2, hl2, hc3] at he2
  exact he2

private theorem iter_width_ge (s : Nat → Nat) (L k : Nat) :
    L ≤ (iterPairs s L k).1 := by
  induction k with
  | zero => exact Nat.le_refl L
  | succ k ih =>
      change L ≤ nextWidth (iterPairs s L k).2 (iterPairs s L k).1
      unfold nextWidth
      split <;> omega

/-- All seven third coefficients are forced along the SAME six-step history.
The initial support is an explicit hypothesis, not a claim about all head74 rows. -/
theorem six_step_third_alignment
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 6,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18) :
    s 2 = 9 ∧
    (iterPairs s L 1).2 2 = 18 ∧
    (iterPairs s L 2).2 2 = 17 ∧
    (iterPairs s L 3).2 2 = 16 ∧
    (iterPairs s L 4).2 2 = 14 ∧
    (iterPairs s L 5).2 2 = 9 ∧
    (iterPairs s L 6).2 2 = 9 := by
  let v := iterPairs s L 1
  let r := iterPairs s L 2
  let u := iterPairs s L 3
  let t := iterPairs s L 4
  let p := iterPairs s L 5
  let q := iterPairs s L 6
  have hv : Admissible v.1 v.2 := iterPairs_admissible s L 1 ha
  have hr : Admissible r.1 r.2 := iterPairs_admissible s L 2 ha
  have hu : Admissible u.1 u.2 := iterPairs_admissible s L 3 ha
  have ht : Admissible t.1 t.2 := iterPairs_admissible s L 4 ha
  have hp : Admissible p.1 p.2 := iterPairs_admissible s L 5 ha
  have hvL : 3 ≤ v.1 := Nat.le_trans hL (iter_width_ge s L 1)
  have hrL : 3 ≤ r.1 := Nat.le_trans hL (iter_width_ge s L 2)
  have huL : 3 ≤ u.1 := Nat.le_trans hL (iter_width_ge s L 3)
  have htL : 3 ≤ t.1 := Nat.le_trans hL (iter_width_ge s L 4)
  have hpL : 3 ≤ p.1 := Nat.le_trans hL (iter_width_ge s L 5)
  have hcS : carry s L = 0 := hclock ⟨0, by decide⟩
  have hcV : carry v.2 v.1 = 1 := hclock ⟨1, by decide⟩
  have hcR : carry r.2 r.1 = 0 := hclock ⟨2, by decide⟩
  have hcU : carry u.2 u.1 = 1 := hclock ⟨3, by decide⟩
  have hcT : carry t.2 t.1 = 0 := hclock ⟨4, by decide⟩
  have hcP : carry p.2 p.1 = 0 := hclock ⟨5, by decide⟩
  have hsHead : s 0 = 7 ∧ s 1 = 4 := hheads ⟨0, by decide⟩
  have hvHead : v.2 0 = 14 ∧ v.2 1 = 8 := hheads ⟨1, by decide⟩
  have hrHead : r.2 0 = 5 ∧ r.2 1 = 13 := hheads ⟨2, by decide⟩
  have huHead : u.2 0 = 11 ∧ u.2 1 = 7 := hheads ⟨3, by decide⟩
  have htHead : t.2 0 = 2 ∧ t.2 1 = 9 := hheads ⟨4, by decide⟩
  have hpHead : p.2 0 = 5 ∧ p.2 1 = 9 := hheads ⟨5, by decide⟩
  have hqHead : q.2 0 = 11 ∧ q.2 1 = 9 := hheads ⟨6, by decide⟩
  have hSV := nongrowth74_third s L ha hL hcS hsHead.1 hsHead.2 hvHead.2 hthird
  have hv2 : v.2 2 = 18 := hSV.2
  have hr2 : r.2 2 = 17 :=
    growth148_third v.2 v.1 hv hvL hcV hvHead.1 hvHead.2 hv2
  have hu2cases : u.2 2 = 15 ∨ u.2 2 = 16 :=
    nongrowth513_third r.2 r.1 hr hrL hcR hrHead.1 hrHead.2 hr2
  have htu : t.2 2 + 2 = u.2 2 :=
    growth117_third_link u.2 u.1 hu huL hcU huHead.1 huHead.2 hu2cases
  have htlo : 13 ≤ t.2 2 := by omega
  have hthi : t.2 2 ≤ 14 := by omega
  have hpt : p.2 2 + 19 ≤ 2 * t.2 2 :=
    nongrowth29_third_bound t.2 t.1 ht htL hcT htHead.1 htHead.2 htlo hthi
  have hpq : 9 ≤ p.2 2 ∧ (p.2 2 = 9 → q.2 2 = 9) :=
    nongrowth59_to_outer11 p.2 p.1 hp hpL hcP hpHead.1 hpHead.2 hqHead.1
  have hpLo : 9 ≤ p.2 2 := hpq.1
  have ht2 : t.2 2 = 14 := by omega
  have hp2 : p.2 2 = 9 := by omega
  have hu2 : u.2 2 = 16 := by omega
  have hq2 : q.2 2 = 9 := hpq.2 hp2
  exact ⟨hSV.1, hv2, hr2, hu2, ht2, hp2, hq2⟩

private theorem canonical_iter_agree
    (n : Nat) (s e : Nat → Nat) (L k W : Nat)
    (hs : Canonical n s L) (he : Canonical (orbit n k) e W) :
    (iterPairs (columnSum s L) L k).1 = W ∧
    (∀ i, i < W →
      (iterPairs (columnSum s L) L k).2 i = columnSum e W i) ∧
    carry (iterPairs (columnSum s L) L k).2
      (iterPairs (columnSum s L) L k).1 = carry (columnSum e W) W := by
  obtain ⟨f, hf, hrep⟩ := iterPairs_representation
    n s (columnSum s L) L k hs (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree
    (orbit n k) f e (iterPairs (columnSum s L) L k).1 W hf he
  have hcols' : ∀ i, i < W →
      (iterPairs (columnSum s L) L k).2 i = columnSum e W i := by
    intro i hi
    exact (hrep i (by omega)).symm.trans (hcols i (by omega))
  refine ⟨hw, hcols', ?_⟩
  rw [hw]
  exact carry_congr_upto _ _ W hcols' W (Nat.le_refl W)

/-- Independently supplied canonical digits and widths are all bound to the
same ordinary orbit. No arbitrary inverse witnesses or tail identifications
are used: only within-width columns and the actual complete carry agree. -/
theorem canonical_six_step_third_alignment
    (n : Nat) (s v r u t p q : Nat → Nat) (L A B C D E W : Nat)
    (hs : Canonical n s L)
    (hv : Canonical (orbit n 1) v A)
    (hr : Canonical (orbit n 2) r B)
    (hu : Canonical (orbit n 3) u C)
    (ht : Canonical (orbit n 4) t D)
    (hp : Canonical (orbit n 5) p E)
    (hq : Canonical (orbit n 6) q W)
    (hL : 3 ≤ L)
    (hclock :
      carry (columnSum s L) L = 0 ∧
      carry (columnSum v A) A = 1 ∧
      carry (columnSum r B) B = 0 ∧
      carry (columnSum u C) C = 1 ∧
      carry (columnSum t D) D = 0 ∧
      carry (columnSum p E) E = 0)
    (hheads :
      (columnSum s L 0 = 7 ∧ columnSum s L 1 = 4) ∧
      (columnSum v A 0 = 14 ∧ columnSum v A 1 = 8) ∧
      (columnSum r B 0 = 5 ∧ columnSum r B 1 = 13) ∧
      (columnSum u C 0 = 11 ∧ columnSum u C 1 = 7) ∧
      (columnSum t D 0 = 2 ∧ columnSum t D 1 = 9) ∧
      (columnSum p E 0 = 5 ∧ columnSum p E 1 = 9) ∧
      (columnSum q W 0 = 11 ∧ columnSum q W 1 = 9))
    (hthird : columnSum s L 2 = 9 ∨
      columnSum s L 2 = 17 ∨ columnSum s L 2 = 18) :
    columnSum s L 2 = 9 ∧
    columnSum v A 2 = 18 ∧
    columnSum r B 2 = 17 ∧
    columnSum u C 2 = 16 ∧
    columnSum t D 2 = 14 ∧
    columnSum p E 2 = 9 ∧
    columnSum q W 2 = 9 := by
  let seed := columnSum s L
  have ha : Admissible L seed := NormalizationBridge.canonical_admissible n s L hs
  obtain ⟨hvW, hvCols, hvCarry⟩ := canonical_iter_agree n s v L 1 A hs hv
  obtain ⟨hrW, hrCols, hrCarry⟩ := canonical_iter_agree n s r L 2 B hs hr
  obtain ⟨huW, huCols, huCarry⟩ := canonical_iter_agree n s u L 3 C hs hu
  obtain ⟨htW, htCols, htCarry⟩ := canonical_iter_agree n s t L 4 D hs ht
  obtain ⟨hpW, hpCols, hpCarry⟩ := canonical_iter_agree n s p L 5 E hs hp
  obtain ⟨hqW, hqCols, hqCarry⟩ := canonical_iter_agree n s q L 6 W hs hq
  have hA : 3 ≤ A := by
    rw [← hvW]
    exact Nat.le_trans hL (iter_width_ge seed L 1)
  have hB : 3 ≤ B := by
    rw [← hrW]
    exact Nat.le_trans hL (iter_width_ge seed L 2)
  have hC : 3 ≤ C := by
    rw [← huW]
    exact Nat.le_trans hL (iter_width_ge seed L 3)
  have hD : 3 ≤ D := by
    rw [← htW]
    exact Nat.le_trans hL (iter_width_ge seed L 4)
  have hE : 3 ≤ E := by
    rw [← hpW]
    exact Nat.le_trans hL (iter_width_ge seed L 5)
  have hW : 3 ≤ W := by
    rw [← hqW]
    exact Nat.le_trans hL (iter_width_ge seed L 6)
  rcases hclock with ⟨hcS, hcV, hcR, hcU, hcT, hcP⟩
  rcases hheads with ⟨hS, hV, hR, hU, hT, hP, hQ⟩
  have hc : ∀ k : Fin 6,
      carry (iterPairs seed L k.val).2 (iterPairs seed L k.val).1 =
        ([0, 1, 0, 1, 0, 0] : List Nat).getD k.val 0 := by
    rintro ⟨k, hk⟩
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk' with hk' | hk' | hk' | hk' | hk' | hk' <;> subst k
    · exact hcS
    · exact hvCarry.trans hcV
    · exact hrCarry.trans hcR
    · exact huCarry.trans hcU
    · exact htCarry.trans hcT
    · exact hpCarry.trans hcP
  have hh : ∀ k : Fin 7,
      (iterPairs seed L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs seed L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0 := by
    rintro ⟨k, hk⟩
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk' with hk' | hk' | hk' | hk' | hk' | hk' | hk' <;> subst k
    · exact hS
    · exact ⟨(hvCols 0 (by omega)).trans hV.1, (hvCols 1 (by omega)).trans hV.2⟩
    · exact ⟨(hrCols 0 (by omega)).trans hR.1, (hrCols 1 (by omega)).trans hR.2⟩
    · exact ⟨(huCols 0 (by omega)).trans hU.1, (huCols 1 (by omega)).trans hU.2⟩
    · exact ⟨(htCols 0 (by omega)).trans hT.1, (htCols 1 (by omega)).trans hT.2⟩
    · exact ⟨(hpCols 0 (by omega)).trans hP.1, (hpCols 1 (by omega)).trans hP.2⟩
    · exact ⟨(hqCols 0 (by omega)).trans hQ.1, (hqCols 1 (by omega)).trans hQ.2⟩
  obtain ⟨hs2, hv2, hr2, hu2, ht2, hp2, hq2⟩ :=
    six_step_third_alignment seed L ha hL hc hh hthird
  exact ⟨hs2,
    (hvCols 2 (by omega)).symm.trans hv2,
    (hrCols 2 (by omega)).symm.trans hr2,
    (huCols 2 (by omega)).symm.trans hu2,
    (htCols 2 (by omega)).symm.trans ht2,
    (hpCols 2 (by omega)).symm.trans hp2,
    (hqCols 2 (by omega)).symm.trans hq2⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment.six_step_third_alignment
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment.canonical_six_step_third_alignment
end P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment
