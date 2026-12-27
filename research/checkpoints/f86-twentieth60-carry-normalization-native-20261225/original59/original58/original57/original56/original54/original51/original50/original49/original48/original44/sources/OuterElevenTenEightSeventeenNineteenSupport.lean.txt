import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwentySupport

/-!
SOURCE_ONLY_UNCOMPILED.
A symbolic finite-width obstruction removes (17,4,9,1) from the pending
twenty-row refinement. That imported source is explicitly pending, not a
compiled theorem admission. The same original seventeen binders, fourteen
premises and five branch implications are retained. No model is run.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenNineteenSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- Original coordinate order: U10, Q9, Q10, and carry Q(L-10). -/
def nineteenRows : List (Nat × Nat × Nat × Nat) :=
  [
    (11, 1, 9, 0),
    (11, 1, 9, 1),
    (11, 1, 15, 1),
    (11, 1, 17, 1),
    (11, 1, 18, 1),
    (11, 2, 0, 0),
    (11, 2, 2, 0),
    (12, 2, 3, 0),
    (12, 2, 4, 0),
    (12, 2, 5, 0),
    (13, 2, 11, 1),
    (13, 2, 12, 1),
    (13, 2, 13, 1),
    (13, 2, 14, 1),
    (14, 1, 9, 0),
    (14, 1, 9, 1),
    (14, 2, 0, 0),
    (17, 4, 5, 0),
    (18, 4, 14, 1)
  ]

def NineteenSupport (u q9 q10 k : Nat) : Prop :=
  (u, q9, q10, k) ∈ nineteenRows ∧ u ≠ 15 ∧
    (u = 17 → q9 = 4 → q10 = 9 → k = 1)

private theorem filtered_rows :
    OuterElevenTenEightSeventeenTwentySupport.twentyRows.filter
      (fun p => decide (p ≠ (17, 4, 9, 1))) = nineteenRows := by
  rfl

private theorem refine_support (u q9 q10 k : Nat)
    (h : OuterElevenTenEightSeventeenTwentySupport.TwentySupport u q9 q10 k)
    (hne : (u, q9, q10, k) ≠ (17, 4, 9, 1)) :
    NineteenSupport u q9 q10 k := by
  have hb : decide ((u, q9, q10, k) ≠ (17, 4, 9, 1)) = true :=
    decide_eq_true_eq.mpr hne
  have hm : (u, q9, q10, k) ∈
      OuterElevenTenEightSeventeenTwentySupport.twentyRows.filter
        (fun p => decide (p ≠ (17, 4, 9, 1))) :=
    List.mem_filter.mpr ⟨h.1, hb⟩
  rw [filtered_rows] at hm
  exact ⟨hm, h.2.1, h.2.2⟩

private theorem nine_cut (b : Nat) (hb : b ≤ 1)
    (h : (9 + b) / 10 = 1) : b = 1 := by
  omega

private theorem residue_nine_cut (x b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (h : (x % 10 + b) / 10 = 1) : x = 9 ∧ b = 1 := by
  have hm : x % 10 < 10 := Nat.mod_lt x (by decide)
  omega

private theorem four_low_zero (b : Nat) (hb : b ≤ 1) :
    (4 + b) / 10 = 0 := by
  omega

private theorem reflected_succ_index (L i : Nat) :
    (L + 1) - (i + 1) = L - i := by
  omega

private theorem reflected_previous_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private theorem width_sub_eleven (L : Nat) :
    (L + 1) - 11 = L - 10 := by
  omega

private theorem ten_width_cases (L : Nat) (hL : 10 ≤ L) :
    L = 10 ∨ 11 ≤ L := by
  omega

private def NineState (q B : Nat → Nat) (L i : Nat) : Prop :=
  q i = 9 ∧ carry q i = 0 ∧
  carry q (L - i) = 1 ∧ carry B (L - i) = 1

/-- A one-column transport on two SAME complete symmetric rows. -/
private theorem nine_state_step
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hg : carry q L = 1)
    (hB : Admissible (L + 1) (nextColumns q L))
    (i : Nat) (hi : i + 1 < L)
    (hstate : NineState q (nextColumns q L) L i) :
    NineState q (nextColumns q L) L (i + 1) := by
  let B := nextColumns q L
  obtain ⟨hqi, hlow, hhigh, hBhigh⟩ := hstate
  have hi0 : i < L := Nat.lt_trans (Nat.lt_succ_self i) hi
  have hqbit : carry q (L - (i + 1)) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L - (i + 1)) (Nat.sub_le L (i + 1))
  have hBbit : carry B (L - (i + 1)) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 (L - (i + 1))
      (Nat.le_trans (Nat.sub_le L (i + 1)) (Nat.le_succ L))
  have hqrec : carry q (L - i) =
      (q i + carry q (L - (i + 1))) / 10 := by
    simpa only [reflected_previous_index] using
      (folded_carry_transition q L i hi0 hq.2.2.2.1).2
  have hqnext : carry q (L - (i + 1)) = 1 := by
    apply nine_cut _ hqbit
    rw [hqi] at hqrec
    exact hqrec.symm.trans hhigh
  have hlownext : carry q (i + 1) = 0 := by
    change (q i + carry q i) / 10 = 0
    rw [hqi, hlow]
  have hdelay : extended q L (L - (i + 1)) = 0 := by
    have h := folded_delay_update q L i hi0 hq.2.2.2.1
    simpa only [reflected_previous_index, hqi, hqnext] using h
  have hBnext : B (i + 1) = q (i + 1) % 10 := by
    have h := folded_emission_overflow q L (i + 1) hi hg
    simpa only [B, hlownext, Nat.add_zero, hdelay] using h
  have hBrec : carry B (L - i) =
      (B (i + 1) + carry B (L - (i + 1))) / 10 := by
    have h := (folded_carry_transition B (L + 1) (i + 1)
      (Nat.lt_trans hi (Nat.lt_succ_self L)) hB.2.2.2.1).2
    simpa only [reflected_succ_index, Nat.add_sub_cancel] using h
  have hquot : (q (i + 1) % 10 + carry B (L - (i + 1))) / 10 = 1 := by
    rw [hBnext] at hBrec
    exact hBrec.symm.trans hBhigh
  obtain ⟨hqnine, hBnextcut⟩ :=
    residue_nine_cut (q (i + 1)) (carry B (L - (i + 1)))
      (hq.2.2.1 (i + 1) hi) hBbit hquot
  exact ⟨hqnine, hlownext, hqnext, hBnextcut⟩

/-- Such a nine state cannot persist in a finite symmetric row with q0=11. -/
private theorem growth_nine_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hg : carry q L = 1) (hq0 : q 0 = 11)
    (i : Nat) (hi : i < L)
    (hstate : NineState q (nextColumns q L) L i) : False := by
  have hB : Admissible (L + 1) (nextColumns q L) := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q L hq
  have hprop : ∀ n, i + n < L → NineState q (nextColumns q L) L (i + n) := by
    intro n
    induction n with
    | zero =>
        intro _h
        exact hstate
    | succ n ih =>
        intro hn
        have hj : (i + n) + 1 < L := hn
        have hj0 : i + n < L := Nat.lt_trans (Nat.lt_succ_self (i + n)) hj
        have hnext := nine_state_step q L hq hg hB (i + n) hj (ih hj0)
        exact hnext
  have hlast : i + (L - 1 - i) = L - 1 := by omega
  have hlastbound : i + (L - 1 - i) < L := by omega
  have hlastnine : q (L - 1) = 9 := by
    have h := (hprop (L - 1 - i) hlastbound).1
    rw [hlast] at h
    exact h
  have hsym := hq.2.2.2.1 0 hq.1
  rw [Nat.sub_zero, hq0, hlastnine] at hsym
  exact (by decide : (11 : Nat) ≠ 9) hsym

theorem actual196_0001000_ten_eight_seventeen_nineteen_support
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    NineteenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 4 →
      OuterElevenTenEightSeventeenTwentySupport.NinePlateau
        (nextColumns (Q (columnSum d L) L) L) (L + 1)) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hTwenty :=
    OuterElevenTenEightSeventeenTwentySupport.actual196_0001000_ten_eight_seventeen_twenty_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  have hne : (columnSum d L 10, Q (columnSum d L) L 9, Q (columnSum d L) L 10,
      carry (Q (columnSum d L) L) (L - 10)) ≠ (17, 4, 9, 1) := by
    intro heq
    have hq9 : Q (columnSum d L) L 9 = 4 :=
      congrArg (fun p : Nat × Nat × Nat × Nat => p.2.1) heq
    have hq10 : Q (columnSum d L) L 10 = 9 :=
      congrArg (fun p : Nat × Nat × Nat × Nat => p.2.2.1) heq
    have hcut : carry (Q (columnSum d L) L) (L - 10) = 1 :=
      congrArg (fun p : Nat × Nat × Nat × Nat => p.2.2.2) heq
    have hU : Admissible L (columnSum d L) :=
      NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
    have hT : Admissible L (T (columnSum d L) L) := by
      simpa only [T, nextWidth, hcU, if_true] using
        NormalizationBridge.admissible_next (columnSum d L) L hU
    have hR : Admissible L (R (columnSum d L) L) := by
      simpa only [R, nextWidth, hcT, if_true] using
        NormalizationBridge.admissible_next (T (columnSum d L) L) L hT
    have hQA : Admissible L (Q (columnSum d L) L) := by
      simpa only [Q, nextWidth, hcR, if_true] using
        NormalizationBridge.admissible_next (R (columnSum d L) L) L hR
    have hContinuation :=
      OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
        t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
    rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
    · exact (by decide : ¬ (9 : Nat) ≤ 8)
        (by simpa only [hUfour] using hsmall)
    · rcases hCases with hEight | hNine
      · obtain ⟨_hUfive, _hUsix, _hAzero, _hBzero, _hCone, _hDone,
          _hQthree, _hQfour, _hQfive, _hQlarge, hLten, _hNextCases,
          _a, _p, _V, _W, _ha, _hp, _hVeight, _hWV, _hLW, _hGrowA, _hGrowP,
          _hAP, _hPU, _hGrand, _hPred, _hPcut⟩ := hEight
        have hi10 : 10 < L := by
          rcases ten_width_cases L hLten with hLteneq | hLeleven
          · have hs := hQA.2.2.2.1 0 hQA.1
            have hindex : L - 1 - 0 = 9 := by rw [hLteneq]
            rw [hindex, hQ, hq9] at hs
            exact False.elim ((by decide : (11 : Nat) ≠ 4) hs)
          · exact Nat.lt_of_lt_of_le (by decide : 10 < 11) hLeleven
        have hbit : carry (Q (columnSum d L) L) 9 ≤ 1 :=
          carry_bounded (Q (columnSum d L) L) L hQA.2.2.1 9
            (Nat.le_of_lt (Nat.lt_trans (by decide : 9 < 10) hi10))
        have hlow : carry (Q (columnSum d L) L) 10 = 0 := by
          change (Q (columnSum d L) L 9 + carry (Q (columnSum d L) L) 9) / 10 = 0
          rw [hq9]
          exact four_low_zero _ hbit
        have hplateau := hTwenty.2 hq9
        have hBcut : carry (nextColumns (Q (columnSum d L) L) L) (L - 10) = 1 := by
          simpa only [width_sub_eleven] using hplateau.2.2.2.1
        exact growth_nine_impossible (Q (columnSum d L) L) L hQA hg hQ
          10 hi10 ⟨hq10, hlow, hcut, hBcut⟩
      · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
        exact (by decide : (8 : Nat) ≠ 9) hcontr
  exact ⟨refine_support _ _ _ _ hTwenty.1 hne, hTwenty.2⟩

#print axioms actual196_0001000_ten_eight_seventeen_nineteen_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenNineteenSupport
