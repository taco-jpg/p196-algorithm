import P196.Direct196Overflow.AZeroSmallEntrance
import P196.Direct196Overflow.AZeroRunCarry

/-!
Exclude the initial14 move in the established neutral Route of the
remaining A ancestry. The same four ordinary antecedents are retained.
The scalar contradiction occurs before any late prefix guard is used.
-/
namespace Direct196Overflow.AZeroFirstMove

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage

set_option autoImplicit false
set_option Elab.async false

private theorem seven_column (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 1)
    (hh : (a + b) / 10 = 1)
    (he : 7 + 10 * (a / 10 + 1) = 2 * a + b) :
    a = 13 := by
  have hd : a / 10 = 0 ∨ a / 10 = 1 := by omega
  rcases hd with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he
    omega

private theorem thirteen_column (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 1)
    (hh : (a + b) / 10 = 1)
    (he : 13 + 10 * ((a + 1) / 10 + 1) = 2 * a + 1 + b) :
    a = 16 := by
  have hd : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  rcases hd with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he
    omega

/-- The four actual ancestor rows of841414 would have fourth coefficients
7,13,16, while the final small entrance1011 requires at most11. -/
theorem actual_841414_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,14,14]) : False := by
  have h0 : columnSum d L 0 = 8 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 4 [8,4,14,14]
      hp 0 (by decide)
  have h1 : columnSum d L 1 = 4 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 4 [8,4,14,14]
      hp 1 (by decide)
  have h2 : columnSum d L 2 = 14 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 4 [8,4,14,14]
      hp 2 (by decide)
  have h3 : columnSum d L 3 = 14 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 4 [8,4,14,14]
      hp 3 (by decide)
  obtain ⟨e,f,g,he,hf,hg,hge,hgf,hgg,hpe,hpf,hpg,hce,hcf,hcg⟩ :=
    AZeroTripleHistory.previous_three_triple_rows t L d (by omega) (by omega)
      hcan h0 h1 (Or.inr h2)
  let qe := columnSum e L
  let qf := columnSum f L
  let qg := columnSum g L
  change DecimalDigits.carry qe L = 0 at hge
  change DecimalDigits.carry qf L = 0 at hgf
  change DecimalDigits.carry qg L = 0 at hgg
  change ∀ i, i < L → nextColumns qe L i = columnSum d L i at hce
  change ∀ i, i < L → nextColumns qf L i = qe i at hcf
  change ∀ i, i < L → nextColumns qg L i = qf i at hcg
  have hae : Admissible L qe := NormalizationBridge.canonical_admissible _ _ _ he
  have haf : Admissible L qf := NormalizationBridge.canonical_admissible _ _ _ hf
  have hag : Admissible L qg := NormalizationBridge.canonical_admissible _ _ _ hg
  obtain ⟨_,he0,he1,hel2,heh2⟩ :=
    AZeroOuterHistory.halving_boundary qe L 4 hae (by omega) (Or.inr rfl)
      ((hce 0 (by omega)).trans h0) ((hce 1 (by omega)).trans h1)
  obtain ⟨he2,hel3,hem2⟩ :=
    AZeroTripleHistory.third_at_zero_ports qe L hae (by omega) hge hel2 heh2
  rw [hce 2 (by omega),h2] at he2 hem2
  have he2' : qe 2 = 7 := he2
  have heh3 : DecimalDigits.carry qe (L - 3) = 0 := by omega
  have he3 : qe 3 = 7 :=
    (AZeroRunCarry.nongrowth_even_zero_ports_public qe L 3 7 hae (by omega)
      hge hel3 heh3 ((hce 3 (by omega)).trans h3)).1
  obtain ⟨_,hf0,hf1,hfl2,hfh2⟩ :=
    AZeroOuterHistory.halving_boundary qf L 2 haf (by omega) (Or.inl rfl)
      ((hcf 0 (by omega)).trans he0) ((hcf 1 (by omega)).trans he1)
  obtain ⟨hf2,hfl3,hfm2⟩ :=
    AZeroTripleHistory.third_at_zero_ports qf L haf (by omega) hgf hfl2 hfh2
  rw [hcf 2 (by omega),he2'] at hf2 hfm2
  have hf2' : qf 2 = 3 := hf2
  have hfh3 : DecimalDigits.carry qf (L - 3) = 1 := by omega
  have hfl4 : DecimalDigits.carry qf 4 = qf 3 / 10 := by
    change (qf 3 + DecimalDigits.carry qf 3) / 10 = qf 3 / 10
    rw [hfl3,Nat.add_zero]
  have hfp3 := (folded_carry_transition qf L 3 (by omega) haf.2.2.2.1).2
  have hfh : (qf 3 + DecimalDigits.carry qf (L - 4)) / 10 = 1 := by
    rw [show L - 1 - 3 = L - 4 by omega,hfh3] at hfp3
    exact hfp3.symm
  have hfe3 := next_column_no_overflow qf L 3 (by omega) haf.2.2.2.1 hgf
  have hfcol : 7 + 10 * (qf 3 / 10 + 1) =
      2 * qf 3 + DecimalDigits.carry qf (L - 4) := by
    simpa only [hcf 3 (by omega),he3,Nat.reduceAdd,
      hfl3,hfl4,hfh3,show L - 1 - 3 = L - 4 by omega,
      Nat.add_zero] using hfe3
  have hf3 : qf 3 = 13 := seven_column (qf 3)
    (DecimalDigits.carry qf (L - 4)) (haf.2.2.1 3 (by omega))
    (carry_bounded qf L haf.2.2.1 (L - 4) (by omega)) hfh hfcol
  obtain ⟨_,_,_,_,hgl3,_,hgm2⟩ :=
    AZeroTripleHistory.small_triple_source qg L hag (by omega)
      ((hcg 0 (by omega)).trans hf0) ((hcg 1 (by omega)).trans hf1)
      (Or.inr ((hcg 2 (by omega)).trans hf2'))
  rw [hcg 2 (by omega),hf2'] at hgm2
  have hgh3 : DecimalDigits.carry qg (L - 3) = 1 := by omega
  have hgl4 : DecimalDigits.carry qg 4 = (qg 3 + 1) / 10 := by
    change (qg 3 + DecimalDigits.carry qg 3) / 10 = (qg 3 + 1) / 10
    rw [hgl3]
  have hgp3 := (folded_carry_transition qg L 3 (by omega) hag.2.2.2.1).2
  have hgh : (qg 3 + DecimalDigits.carry qg (L - 4)) / 10 = 1 := by
    rw [show L - 1 - 3 = L - 4 by omega,hgh3] at hgp3
    exact hgp3.symm
  have hge3 := next_column_no_overflow qg L 3 (by omega) hag.2.2.2.1 hgg
  have hgcol : 13 + 10 * ((qg 3 + 1) / 10 + 1) =
      2 * qg 3 + 1 + DecimalDigits.carry qg (L - 4) := by
    simpa only [hcg 3 (by omega),hf3,Nat.reduceAdd,
      hgl3,hgl4,hgh3,show L - 1 - 3 = L - 4 by omega] using hge3
  have hg3 : qg 3 = 16 := thirteen_column (qg 3)
    (DecimalDigits.carry qg (L - 4)) (hag.2.2.1 3 (by omega))
    (carry_bounded qg L hag.2.2.1 (L - 4) (by omega)) hgh hgcol
  have hbound := AZeroSmallEntrance.actual_one_zero_eleven_fourth_bound
    (t - 3) L g (by omega) hL hg hpg
  change qg 3 ≤ 11 at hbound
  omega

private theorem route_first_move_second (a b : Nat) (w : List Nat) (finish : Nat)
    (hr : Route 1 (a :: b :: w) finish) (ha : a = 14) : b = 14 := by
  have hsecond : ∀ (v : Nat) (tail : List Nat) (s : Nat),
      Route 2 (v :: tail) s → v = 14 := by
    intro v tail s h
    cases h with
    | hold hs _ => simp [canHold] at hs
    | move _ => rfl
  cases hr with
  | hold _ _ => omega
  | move htail => exact hsecond b w finish htail

/-- The initial move14 of the old Route is impossible; its actual first
neutral coefficient must be9. The retained Route still controls its tail. -/
theorem actual_initial_neutral_hold (t L n finish : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 8) (h1 : columnSum d L 1 = 4)
    (hr : Route 1 (interval (columnSum d L) 2 (n + 2)) finish) :
    columnSum d L 2 = 9 := by
  have hfirst := AZeroTripleHistory.neutral_first_coefficient
    (columnSum d L) (n + 1) finish hr
  rcases hfirst with h9 | h14
  · exact h9
  · have h3 : columnSum d L 3 = 14 :=
      route_first_move_second (columnSum d L 2) (columnSum d L 3)
        (interval (columnSum d L) 4 n) finish hr h14
    have hp : wordPrefix (columnSum d L) 4 = [8,4,14,14] := by
      change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3] = [8,4,14,14]
      rw [h0,h1,h14,h3]
    exact False.elim (actual_841414_impossible t L d ht hL hcan hp)

theorem previous_sixteen_nines_initial_hold (t L n : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 5 ≤ L) (hfit : n + 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 16)
    (hnine : ∀ j, j < n + 3 → columnSum d L (j + 1) = 9) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 3 = [8,4,9] ∧
      Route 1 (interval (columnSum e L) 2 (n + 2))
        (state (DecimalDigits.carry (columnSum e L) (2 + (n + 2)))
          (DecimalDigits.carry (columnSum e L) (L - (2 + (n + 2))))) ∧
      ∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i := by
  obtain ⟨e,he,hg,he0,he1,hr,hcols⟩ :=
    AZeroEarlierRoute.previous_sixteen_nine_run t L (n + 2) d
      (by omega) (by omega) (by omega) hcan h0
      (by intro j hj; exact hnine j (by omega))
  have he2 := actual_initial_neutral_hold (t - 1) L n
    (state (DecimalDigits.carry (columnSum e L) (2 + (n + 2)))
      (DecimalDigits.carry (columnSum e L) (L - (2 + (n + 2)))))
    e (by omega) hL he he0 he1 hr
  have hprefix : wordPrefix (columnSum e L) 3 = [8,4,9] := by
    change [columnSum e L 0,columnSum e L 1,columnSum e L 2] = [8,4,9]
    rw [he0,he1,he2]
  exact ⟨e,he,hg,hprefix,hr,hcols⟩

#print axioms actual_841414_impossible
#print axioms actual_initial_neutral_hold
#print axioms previous_sixteen_nines_initial_hold
end Direct196Overflow.AZeroFirstMove
