import P196.Direct196Overflow.AZeroFirstMove
import P196.Direct196Overflow.AZeroHoldFourth

/-!
A coupling between the next neutral letter and the SAME earlier ordinary
history. The isolated fourth14 alternative of HoldFourth is valid; the
following forced14 would require a fifth coefficient16 in the1011 row,
but its genuine overflowing predecessor bounds that coefficient by12.
No inverse grammar or finite census is introduced.
-/
namespace Direct196Overflow.AZeroSecondHold

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage

set_option autoImplicit false
set_option Elab.async false

private theorem scalar_data (q : Nat → Nat) (L i y l h : Nat)
    (ha : Admissible L q) (hi : i < L)
    (hg : DecimalDigits.carry q L = 0)
    (hl : DecimalDigits.carry q i = l)
    (hh : DecimalDigits.carry q (L - i) = h)
    (hy : nextColumns q L i = y) :
    (q i + DecimalDigits.carry q (L - 1 - i)) / 10 = h ∧
      y + 10 * ((q i + l) / 10 + h) =
        2 * q i + l + DecimalDigits.carry q (L - 1 - i) := by
  have hp := (folded_carry_transition q L i hi ha.2.2.2.1).2
  rw [hh] at hp
  have hc : DecimalDigits.carry q (i + 1) = (q i + l) / 10 := by
    change (q i + DecimalDigits.carry q i) / 10 = (q i + l) / 10
    rw [hl]
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hg
  rw [hy,hl,hh,hc] at he
  exact ⟨hp.symm,he⟩

private theorem fourteen_low_one_high_zero (a b : Nat)
    (_ha : a ≤ 18) (hb : b ≤ 1) (hh : (a + b) / 10 = 0)
    (he : 14 + 10 * ((a + 1) / 10) = 2 * a + 1 + b) :
    a = 6 := by
  have hd : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  rcases hd with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he
    omega

private theorem six_low_zero_high_one (a b : Nat)
    (_ha : a ≤ 18) (hb : b ≤ 1) (hh : (a + b) / 10 = 1)
    (he : 6 + 10 * (a / 10 + 1) = 2 * a + b) :
    a = 13 := by
  have hd : a / 10 = 0 ∨ a / 10 = 1 := by omega
  rcases hd with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he
    omega

private theorem thirteen_low_zero_high_one (a b : Nat)
    (_ha : a ≤ 18) (hb : b ≤ 1) (hh : (a + b) / 10 = 1)
    (he : 13 + 10 * (a / 10 + 1) = 2 * a + b) :
    a = 16 := by
  have hd : a / 10 = 0 ∨ a / 10 = 1 := by omega
  rcases hd with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he
    omega

/-- The fifth coefficient of a genuine overflowing image has a delayed
digit at most3 when its SAME source's fourth coefficient is2 or11. -/
theorem overflow_fifth_bound (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hg : DecimalDigits.carry q L = 1)
    (hq : q 3 = 2 ∨ q 3 = 11) :
    nextColumns q L 4 ≤ 12 := by
  have he := folded_emission_overflow q L 4 (by omega) hg
  have hd := folded_delay_update q L 3 (by omega) ha.2.2.2.1
  have hd' : extended q L (L - 4) =
      (q 3 + DecimalDigits.carry q (L - 4)) % 10 := by
    simpa only [Nat.reduceAdd,show L - 1 - 3 = L - 4 by omega] using hd
  have hb := carry_bounded q L ha.2.2.1 (L - 4) (by omega)
  have hsmall : (q 3 + DecimalDigits.carry q (L - 4)) % 10 ≤ 3 := by
    rcases hq with htwo | heleven
    · rw [htwo]
      omega
    · rw [heleven]
      omega
  rw [hd'] at he
  omega

/-- This five-column opening is impossible in the actual196 orbit.
The three nongrowth rows and the earlier overflowing row belong to the
same original clock. No late prefix guard is required. -/
theorem actual_8491414_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [8,4,9,14,14]) : False := by
  have h0 : columnSum d L 0 = 8 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 5 [8,4,9,14,14] hp 0 (by decide)
  have h1 : columnSum d L 1 = 4 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 5 [8,4,9,14,14] hp 1 (by decide)
  have h2 : columnSum d L 2 = 9 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 5 [8,4,9,14,14] hp 2 (by decide)
  have h3 : columnSum d L 3 = 14 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 5 [8,4,9,14,14] hp 3 (by decide)
  have h4 : columnSum d L 4 = 14 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum d L) 5 [8,4,9,14,14] hp 4 (by decide)
  obtain ⟨e,f,g,he,hf,hg,hge,hgf,hgg,_,_,hpg,hce,hcf,hcg⟩ :=
    AZeroTripleHistory.previous_three_triple_rows t L d (by omega) (by omega)
      hcan h0 h1 (Or.inl h2)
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
  obtain ⟨g',a,hg',ha,_,hga,_,_,_,hca,hcases⟩ :=
    AZeroHoldFourth.previous_initial_hold_fourth t L d ht (by omega)
      hcan h0 h1 h2 (Or.inr h3)
  have hselected : columnSum g' L 3 = 3 ∧
      DecimalDigits.carry (columnSum g' L) (L - 4) = 1 ∧
      (columnSum a (L - 1) 3 = 2 ∨ columnSum a (L - 1) 3 = 11) := by
    rcases hcases with hzero | hhold | hmove
    · omega
    · omega
    · exact ⟨hmove.2.1,hmove.2.2.1,hmove.2.2.2⟩
  obtain ⟨_,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hg hg'
  have hsame : ∀ i, i < L → qg i = columnSum g' L i := by
    intro i hi
    simp only [qg,columnSum,reflected]
    rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]
  have hg3 : qg 3 = 3 := (hsame 3 (by omega)).trans hselected.1
  have hgh4 : DecimalDigits.carry qg (L - 4) = 1 := by
    rw [carry_congr_upto qg (columnSum g' L) L hsame (L - 4) (by omega)]
    exact hselected.2.1
  have hgbound : qg 4 ≤ 12 := by
    have hb := overflow_fifth_bound (columnSum a (L - 1)) (L - 1)
      (NormalizationBridge.canonical_admissible _ _ _ ha) (by omega) hga hselected.2.2
    rw [hca 4 (by omega)] at hb
    rw [hsame 4 (by omega)]
    exact hb

  obtain ⟨_,he0,he1,hel2,heh2⟩ :=
    AZeroOuterHistory.halving_boundary qe L 4 hae (by omega) (Or.inr rfl)
      ((hce 0 (by omega)).trans h0) ((hce 1 (by omega)).trans h1)
  obtain ⟨he2,hel3,hem2⟩ :=
    AZeroTripleHistory.third_at_zero_ports qe L hae (by omega) hge hel2 heh2
  rw [hce 2 (by omega),h2] at he2 hem2
  have he2' : qe 2 = 4 := he2
  have heh3 : DecimalDigits.carry qe (L - 3) = 1 := by omega
  obtain ⟨_,hf0,hf1,hfl2,hfh2⟩ :=
    AZeroOuterHistory.halving_boundary qf L 2 haf (by omega) (Or.inl rfl)
      ((hcf 0 (by omega)).trans he0) ((hcf 1 (by omega)).trans he1)
  obtain ⟨hf2,hfl3,hfm2⟩ :=
    AZeroTripleHistory.third_at_zero_ports qf L haf (by omega) hgf hfl2 hfh2
  rw [hcf 2 (by omega),he2'] at hf2 hfm2
  have hf2' : qf 2 = 2 := hf2
  have hfh3 : DecimalDigits.carry qf (L - 3) = 0 := by omega
  obtain ⟨_,_,_,_,hgl3,_,hgm2⟩ :=
    AZeroTripleHistory.small_triple_source qg L hag (by omega)
      ((hcg 0 (by omega)).trans hf0) ((hcg 1 (by omega)).trans hf1)
      (Or.inl ((hcg 2 (by omega)).trans hf2'))
  rw [hcg 2 (by omega),hf2'] at hgm2
  have hgh3 : DecimalDigits.carry qg (L - 3) = 0 := by omega

  have hgcell := (scalar_data qg L 3 (qf 3) 1 0 hag (by omega)
    hgg hgl3 hgh3 (hcg 3 (by omega))).2
  rw [show L - 1 - 3 = L - 4 by omega,hg3,hgh4] at hgcell
  have hf3 : qf 3 = 8 := by omega
  have hfcell := (scalar_data qf L 3 (qe 3) 0 0 haf (by omega)
    hgf hfl3 hfh3 (hcf 3 (by omega))).2
  rw [show L - 1 - 3 = L - 4 by omega,hf3] at hfcell
  have hecell := (scalar_data qe L 3 14 0 1 hae (by omega)
    hge hel3 heh3 ((hce 3 (by omega)).trans h3)).2
  rw [show L - 1 - 3 = L - 4 by omega] at hecell
  have he3b := hae.2.2.1 3 (by omega)
  have hehb := carry_bounded qe L hae.2.2.1 (L - 4) (by omega)
  have hfhb := carry_bounded qf L haf.2.2.1 (L - 4) (by omega)
  have hediv : (qe 3 + 0) / 10 = 1 := by omega
  rw [hediv] at hecell
  have he3 : qe 3 = 17 := by omega
  have heh4 : DecimalDigits.carry qe (L - 4) = 0 := by omega
  have hfh4 : DecimalDigits.carry qf (L - 4) = 1 := by omega
  have hel4 : DecimalDigits.carry qe 4 = 1 := by
    change (qe 3 + DecimalDigits.carry qe 3) / 10 = 1
    rw [he3,hel3]
  have hfl4 : DecimalDigits.carry qf 4 = 0 := by
    change (qf 3 + DecimalDigits.carry qf 3) / 10 = 0
    rw [hf3,hfl3]
  have hgl4 : DecimalDigits.carry qg 4 = 0 := by
    change (qg 3 + DecimalDigits.carry qg 3) / 10 = 0
    rw [hg3,hgl3]

  obtain ⟨hehigh,heemit⟩ := scalar_data qe L 4 14 1 0 hae (by omega)
    hge hel4 heh4 ((hce 4 (by omega)).trans h4)
  have he4 : qe 4 = 6 := fourteen_low_one_high_zero (qe 4)
    (DecimalDigits.carry qe (L - 1 - 4)) (hae.2.2.1 4 (by omega))
    (carry_bounded qe L hae.2.2.1 (L - 1 - 4) (by omega))
    hehigh (by simpa only [Nat.add_zero] using heemit)
  obtain ⟨hfhigh,hfemit⟩ := scalar_data qf L 4 6 0 1 haf (by omega)
    hgf hfl4 hfh4 ((hcf 4 (by omega)).trans he4)
  have hf4 : qf 4 = 13 := six_low_zero_high_one (qf 4)
    (DecimalDigits.carry qf (L - 1 - 4)) (haf.2.2.1 4 (by omega))
    (carry_bounded qf L haf.2.2.1 (L - 1 - 4) (by omega))
    hfhigh (by simpa only [Nat.add_zero] using hfemit)
  obtain ⟨hghigh,hgemit⟩ := scalar_data qg L 4 13 0 1 hag (by omega)
    hgg hgl4 hgh4 ((hcg 4 (by omega)).trans hf4)
  have hg4 : qg 4 = 16 := thirteen_low_zero_high_one (qg 4)
    (DecimalDigits.carry qg (L - 1 - 4)) (hag.2.2.1 4 (by omega))
    (carry_bounded qg L hag.2.2.1 (L - 1 - 4) (by omega))
    hghigh (by simpa only [Nat.add_zero] using hgemit)
  omega

private theorem route_after_initial_hold (q : Nat → Nat) (n finish : Nat)
    (hr : Route 1 (interval q 2 (n + 3)) finish) (h2 : q 2 = 9) :
    q 3 = 9 ∨ (q 3 = 14 ∧ q 4 = 14) := by
  have hnext : ∀ (a b c : Nat) (w : List Nat) (s : Nat),
      Route 1 (a :: b :: c :: w) s → a = 9 →
        b = 9 ∨ (b = 14 ∧ c = 14) := by
    intro a b c w s h ha
    cases h with
    | hold _ htail =>
      cases htail with
      | hold _ _ => exact Or.inl rfl
      | move htail =>
        right
        refine ⟨rfl,?_⟩
        have htwo : Route 2 (c :: w) s := htail
        cases htwo with
        | hold hs _ => simp [canHold] at hs
        | move _ => rfl
    | move _ => change 14 = 9 at ha; omega
  exact hnext (q 2) (q 3) (q 4) (interval q 5 n) finish hr h2

/-- A sufficiently long actual A neutral interval begins with two holds9.
The second hold follows from the new fifth-column obstruction, not from
discarding either isolated fourth-column alternative. -/
theorem actual_initial_two_neutral_holds (t L n finish : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 8) (h1 : columnSum d L 1 = 4)
    (hr : Route 1 (interval (columnSum d L) 2 (n + 3)) finish) :
    columnSum d L 2 = 9 ∧ columnSum d L 3 = 9 := by
  have h2 := AZeroFirstMove.actual_initial_neutral_hold t L (n + 1) finish d
    ht (by omega) hcan h0 h1 (by simpa only [Nat.add_assoc] using hr)
  have hnext := route_after_initial_hold (columnSum d L) n finish hr h2
  refine ⟨h2,?_⟩
  rcases hnext with hhold | hmove
  · exact hhold
  · have hp : wordPrefix (columnSum d L) 5 = [8,4,9,14,14] := by
      change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4] = [8,4,9,14,14]
      rw [h0,h1,h2,hmove.1,hmove.2]
    exact False.elim (actual_8491414_impossible t L d ht hL hcan hp)

/-- The ordinary sixteen/nines entrance retains the SAME predecessor,
entire Route and full successor-column identity, with two initial9s. -/
theorem previous_sixteen_nines_two_holds (t L n : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 6 ≤ L) (hfit : n + 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 16)
    (hnine : ∀ j, j < n + 4 → columnSum d L (j + 1) = 9) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 4 = [8,4,9,9] ∧
      Route 1 (interval (columnSum e L) 2 (n + 3))
        (state (DecimalDigits.carry (columnSum e L) (2 + (n + 3)))
          (DecimalDigits.carry (columnSum e L) (L - (2 + (n + 3))))) ∧
      ∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i := by
  obtain ⟨e,he,hg,he0,he1,hr,hcols⟩ :=
    AZeroEarlierRoute.previous_sixteen_nine_run t L (n + 3) d
      (by omega) (by omega) (by omega) hcan h0
      (by intro j hj; exact hnine j (by omega))
  obtain ⟨he2,he3⟩ := actual_initial_two_neutral_holds (t - 1) L n
    (state (DecimalDigits.carry (columnSum e L) (2 + (n + 3)))
      (DecimalDigits.carry (columnSum e L) (L - (2 + (n + 3)))))
    e (by omega) hL he he0 he1 hr
  have hp : wordPrefix (columnSum e L) 4 = [8,4,9,9] := by
    change [columnSum e L 0,columnSum e L 1,columnSum e L 2,columnSum e L 3] =
      [8,4,9,9]
    rw [he0,he1,he2,he3]
  exact ⟨e,he,hg,hp,hr,hcols⟩

#print axioms overflow_fifth_bound
#print axioms actual_8491414_impossible
#print axioms actual_initial_two_neutral_holds
#print axioms previous_sixteen_nines_two_holds

end Direct196Overflow.AZeroSecondHold
