import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthCarryBoundary

/-! SOURCE_ONLY_UNCOMPILED.
Refines only the SAME actual196 Ten-ninth U5=9 branch. The public theorem
retains the original17 outer binders and14 premises; U4=9 and U5=9 occur
explicitly as implications in the conclusion. The seven-column model is
only a necessary-condition model until its actual-row bridge is applied.
No whole-word occurrence, global obstruction or reachability is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineSeventh

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private structure Seven where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat

private theorem seven_ext (p q : Seven)
    (h0 : p.c0 = q.c0)
    (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4)
    (h5 : p.c5 = q.c5)
    (h6 : p.c6 = q.c6) : p = q := by
  cases p
  cases q
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  rfl

private def readSeven (q : Nat → Nat) : Seven :=
  ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6⟩

private def seedSeven (z : Nat) : Seven := ⟨1, 7, 15, 10, 9, 9, z⟩

private def lowSeven (p : Seven) : Seven :=
  let l0 := 0
  let l1 := (p.c0 + l0) / 10
  let l2 := (p.c1 + l1) / 10
  let l3 := (p.c2 + l2) / 10
  let l4 := (p.c3 + l3) / 10
  let l5 := (p.c4 + l4) / 10
  let l6 := (p.c5 + l5) / 10
  ⟨l0, l1, l2, l3, l4, l5, l6⟩

private def highSeven (p : Seven) (a : Nat) : Seven :=
  let h6 := (p.c6 + a) / 10
  let h5 := (p.c5 + h6) / 10
  let h4 := (p.c4 + h5) / 10
  let h3 := (p.c3 + h4) / 10
  let h2 := (p.c2 + h3) / 10
  let h1 := (p.c1 + h2) / 10
  let h0 := (p.c0 + h1) / 10
  ⟨h0, h1, h2, h3, h4, h5, h6⟩

private def ngSeven (p : Seven) (a : Nat) : Seven :=
  let l := lowSeven p
  let h := highSeven p a
  ⟨(p.c0 + l.c0) % 10 + (p.c0 + h.c1) % 10, (p.c1 + l.c1) % 10 + (p.c1 + h.c2) % 10, (p.c2 + l.c2) % 10 + (p.c2 + h.c3) % 10, (p.c3 + l.c3) % 10 + (p.c3 + h.c4) % 10, (p.c4 + l.c4) % 10 + (p.c4 + h.c5) % 10, (p.c5 + l.c5) % 10 + (p.c5 + h.c6) % 10, (p.c6 + l.c6) % 10 + (p.c6 + a) % 10⟩

private def gSeven (p : Seven) (a : Nat) : Seven :=
  let l := lowSeven p
  let h := highSeven p a
  ⟨(p.c0 + l.c0) % 10 + 1, (p.c1 + l.c1) % 10 + (p.c0 + h.c1) % 10, (p.c2 + l.c2) % 10 + (p.c1 + h.c2) % 10, (p.c3 + l.c3) % 10 + (p.c2 + h.c3) % 10, (p.c4 + l.c4) % 10 + (p.c3 + h.c4) % 10, (p.c5 + l.c5) % 10 + (p.c4 + h.c5) % 10, (p.c6 + l.c6) % 10 + (p.c5 + h.c6) % 10⟩

private abbrev SmallSeven (p : Seven) : Prop :=
  p.c0 ≤ 9 ∧ p.c1 ≤ 9 ∧ p.c2 ≤ 9 ∧ p.c3 ≤ 9 ∧ p.c4 ≤ 9 ∧ p.c5 ≤ 9 ∧ p.c6 ≤ 9

private abbrev NineSeventhSupport (z : Nat) (q : Seven) : Prop :=
  (q.c3 = 7 ∧ q.c4 = 17 ∧ q.c5 = 17 ∧
    ((z = 0 ∧ (q.c6 = 6 ∨ q.c6 = 10 ∨ q.c6 = 11 ∨ q.c6 = 12)) ∨
     (z = 1 ∧ q.c6 = 15))) ∨
  (q.c3 = 9 ∧ q.c4 = 9 ∧ q.c5 = 9 ∧
    (((z = 4 ∨ z = 6 ∨ z = 9) ∧ q.c6 = 9) ∨
     (z = 8 ∧ (q.c6 = 9 ∨ q.c6 = 10 ∨ q.c6 = 11 ∨ q.c6 = 14 ∨ q.c6 = 15))))

/-- Closed19*2^6 necessary-condition certificate, proved by ordinary
kernel decision after eliminating finite universal quantifiers. -/
private theorem finite_nine_seventh_certificate :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      let q := ngSeven (ngSeven (ngSeven (seedSeven z.val) a.val) b.val) c.val
      SmallSeven (ngSeven (ngSeven (gSeven q d.val) e.val) f.val) →
      NineSeventhSupport z.val q := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty]
  repeat' apply And.intro
  all_goals decide

private theorem lowSeven_actual (q : Nat → Nat) :
    lowSeven (readSeven q) =
      ⟨carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6⟩ := by
  rfl

private theorem highSeven_actual (q : Nat → Nat) (L : Nat)
    (hL : 7 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    highSeven (readSeven q) (carry q (L - 7)) =
      ⟨carry q L, carry q (L - 1), carry q (L - 2), carry q (L - 3), carry q (L - 4), carry q (L - 5), carry q (L - 6)⟩ := by
  have h0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 7) hL) hs).2
  have h1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 7) hL) hs).2
  have h2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 7) hL) hs).2
  have h3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 7) hL) hs).2
  have h4 : carry q (L - 4) =
      (q 4 + carry q (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 7) hL) hs).2
  have h5 : carry q (L - 5) =
      (q 5 + carry q (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 7) hL) hs).2
  have h6 : carry q (L - 6) =
      (q 6 + carry q (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 7) hL) hs).2
  apply seven_ext <;> simp only [highSeven, readSeven, h0, h1, h2, h3, h4, h5, h6]

private theorem ngSeven_actual (q : Nat → Nat) (L : Nat)
    (hL : 7 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readSeven (nextColumns q L) = ngSeven (readSeven q) (carry q (L - 7)) := by
  have hl := lowSeven_actual q
  have hh := highSeven_actual q L hL hs
  apply seven_ext
  · change nextColumns q L 0 =
      (q 0 + (lowSeven (readSeven q)).c0) % 10 +
      (q 0 + (highSeven (readSeven q) (carry q (L - 7))).c1) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 7) hL) hs hc
  · change nextColumns q L 1 =
      (q 1 + (lowSeven (readSeven q)).c1) % 10 +
      (q 1 + (highSeven (readSeven q) (carry q (L - 7))).c2) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 7) hL) hs hc
  · change nextColumns q L 2 =
      (q 2 + (lowSeven (readSeven q)).c2) % 10 +
      (q 2 + (highSeven (readSeven q) (carry q (L - 7))).c3) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 7) hL) hs hc
  · change nextColumns q L 3 =
      (q 3 + (lowSeven (readSeven q)).c3) % 10 +
      (q 3 + (highSeven (readSeven q) (carry q (L - 7))).c4) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 7) hL) hs hc
  · change nextColumns q L 4 =
      (q 4 + (lowSeven (readSeven q)).c4) % 10 +
      (q 4 + (highSeven (readSeven q) (carry q (L - 7))).c5) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 7) hL) hs hc
  · change nextColumns q L 5 =
      (q 5 + (lowSeven (readSeven q)).c5) % 10 +
      (q 5 + (highSeven (readSeven q) (carry q (L - 7))).c6) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 7) hL) hs hc
  · change nextColumns q L 6 =
      (q 6 + (lowSeven (readSeven q)).c6) % 10 +
      (q 6 + carry q (L - 7)) % 10
    rw [hl]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 7) hL) hs hc

private theorem gSeven_actual (q : Nat → Nat) (L : Nat)
    (hL : 7 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 1) :
    readSeven (nextColumns q L) = gSeven (readSeven q) (carry q (L - 7)) := by
  have hl := lowSeven_actual q
  have hh := highSeven_actual q L hL hs
  apply seven_ext
  · change nextColumns q L 0 =
      (q 0 + (lowSeven (readSeven q)).c0) % 10 + 1
    rw [hl]
    simpa only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, hc] using
      folded_emission_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 7) hL) hc
  · change nextColumns q L 1 =
      (q 1 + (lowSeven (readSeven q)).c1) % 10 +
      (q 0 + (highSeven (readSeven q) (carry q (L - 7))).c1) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 0
      (Nat.lt_of_lt_of_le (by decide : 0 < 7) hL) hs
    have he := folded_emission_overflow q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 7) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 2 =
      (q 2 + (lowSeven (readSeven q)).c2) % 10 +
      (q 1 + (highSeven (readSeven q) (carry q (L - 7))).c2) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 7) hL) hs
    have he := folded_emission_overflow q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 7) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 3 =
      (q 3 + (lowSeven (readSeven q)).c3) % 10 +
      (q 2 + (highSeven (readSeven q) (carry q (L - 7))).c3) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 7) hL) hs
    have he := folded_emission_overflow q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 7) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 4 =
      (q 4 + (lowSeven (readSeven q)).c4) % 10 +
      (q 3 + (highSeven (readSeven q) (carry q (L - 7))).c4) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 7) hL) hs
    have he := folded_emission_overflow q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 7) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 5 =
      (q 5 + (lowSeven (readSeven q)).c5) % 10 +
      (q 4 + (highSeven (readSeven q) (carry q (L - 7))).c5) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 7) hL) hs
    have he := folded_emission_overflow q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 7) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 6 =
      (q 6 + (lowSeven (readSeven q)).c6) % 10 +
      (q 5 + (highSeven (readSeven q) (carry q (L - 7))).c6) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 7) hL) hs
    have he := folded_emission_overflow q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 7) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
private theorem physical_seven_boundary
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 7 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hg : carry (Q U L) L = 1)
    (h0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) i ≤ 9)
    (hUzero : U 0 = 1) (hUone : U 1 = 7) (hUtwo : U 2 = 15)
    (hUthree : U 3 = 10) (hUfour : U 4 = 9)
    (hUfive : U 5 = 9) :
    NineSeventhSupport (U 6) (readSeven (Q U L)) := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hQad : Admissible L (Q U L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hR
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L + 1)
  let D := nextColumns C (L + 1)
  have hB : Admissible (L + 1) B := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next (Q U L) L hQad
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, B, h0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hLg : 7 ≤ L + 1 := Nat.le_trans hL (Nat.le_succ L)
  let z : Fin 19 := ⟨U 6, Nat.lt_succ_of_le
    (hU.2.2.1 6 (Nat.lt_of_lt_of_le (by decide : 6 < 7) hL))⟩
  let a : Fin 2 := ⟨carry U (L - 7), Nat.lt_succ_of_le
    (carry_bounded U L hU.2.2.1 (L - 7) (Nat.sub_le L 7))⟩
  let b : Fin 2 := ⟨carry (T U L) (L - 7), Nat.lt_succ_of_le
    (carry_bounded (T U L) L hT.2.2.1 (L - 7) (Nat.sub_le L 7))⟩
  let c : Fin 2 := ⟨carry (R U L) (L - 7), Nat.lt_succ_of_le
    (carry_bounded (R U L) L hR.2.2.1 (L - 7) (Nat.sub_le L 7))⟩
  let d : Fin 2 := ⟨carry (Q U L) (L - 7), Nat.lt_succ_of_le
    (carry_bounded (Q U L) L hQad.2.2.1 (L - 7) (Nat.sub_le L 7))⟩
  let e : Fin 2 := ⟨carry B ((L + 1) - 7), Nat.lt_succ_of_le
    (carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 7)
      (Nat.sub_le (L + 1) 7))⟩
  let f : Fin 2 := ⟨carry C ((L + 1) - 7), Nat.lt_succ_of_le
    (carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 7)
      (Nat.sub_le (L + 1) 7))⟩
  have hseed : readSeven U = seedSeven z.val := by
    apply seven_ext
    · exact hUzero
    · exact hUone
    · exact hUtwo
    · exact hUthree
    · exact hUfour
    · exact hUfive
    · rfl
  have hTread := ngSeven_actual U L hL hU.2.2.2.1 hcU
  change readSeven (T U L) = ngSeven (readSeven U) a.val at hTread
  rw [hseed] at hTread
  have hRread := ngSeven_actual (T U L) L hL hT.2.2.2.1 hcT
  change readSeven (R U L) = ngSeven (readSeven (T U L)) b.val at hRread
  rw [hTread] at hRread
  have hQread := ngSeven_actual (R U L) L hL hR.2.2.2.1 hcR
  change readSeven (Q U L) = ngSeven (readSeven (R U L)) c.val at hQread
  rw [hRread] at hQread
  have hBread := gSeven_actual (Q U L) L hL hQad.2.2.2.1 hg
  change readSeven B = gSeven (readSeven (Q U L)) d.val at hBread
  rw [hQread] at hBread
  have hCread := ngSeven_actual B (L + 1) hLg hB.2.2.2.1 h0
  change readSeven C = ngSeven (readSeven B) e.val at hCread
  rw [hBread] at hCread
  have hDread := ngSeven_actual C (L + 1) hLg hC.2.2.2.1 h1
  change readSeven D = ngSeven (readSeven C) f.val at hDread
  rw [hCread] at hDread
  have hDsmall : SmallSeven (readSeven D) := by
    exact ⟨hsmall 0 (Nat.lt_of_lt_of_le (by decide : 0 < 7) hLg),
      hsmall 1 (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLg),
      hsmall 2 (Nat.lt_of_lt_of_le (by decide : 2 < 7) hLg),
      hsmall 3 (Nat.lt_of_lt_of_le (by decide : 3 < 7) hLg),
      hsmall 4 (Nat.lt_of_lt_of_le (by decide : 4 < 7) hLg),
      hsmall 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hLg),
      hsmall 6 (Nat.lt_of_lt_of_le (by decide : 6 < 7) hLg)⟩
  rw [hDread] at hDsmall
  have hresult := finite_nine_seventh_certificate z a b c d e f hDsmall
  rw [← hQread] at hresult
  exact hresult

private theorem canonical_growth_three_small
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n))))) :
    ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (columnSum d L) L)
        (L + 1)) (L + 1) i ≤ 9 := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hpost : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L + 1) hc
    (by simpa only [hpost] using h0)
    (by simpa only [hpost] using h1)
    (by simpa only [hpost] using h2) hpal
  simpa only [hpost] using hsmall

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

theorem actual196_0001000_ten_ninth_nine_seventh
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
    columnSum d L 4 = 9 → columnSum d L 5 = 9 →
      ((Q (columnSum d L) L 3 = 7 ∧
        Q (columnSum d L) L 4 = 17 ∧ Q (columnSum d L) L 5 = 17 ∧
        ((columnSum d L 6 = 0 ∧
          (Q (columnSum d L) L 6 = 6 ∨ Q (columnSum d L) L 6 = 10 ∨
           Q (columnSum d L) L 6 = 11 ∨ Q (columnSum d L) L 6 = 12)) ∨
         (columnSum d L 6 = 1 ∧ Q (columnSum d L) L 6 = 15))) ∨
       (Q (columnSum d L) L 3 = 9 ∧
        Q (columnSum d L) L 4 = 9 ∧ Q (columnSum d L) L 5 = 9 ∧
        (((columnSum d L 6 = 4 ∨ columnSum d L 6 = 6 ∨ columnSum d L 6 = 9) ∧
          Q (columnSum d L) L 6 = 9) ∨
         (columnSum d L 6 = 8 ∧
          (Q (columnSum d L) L 6 = 9 ∨ Q (columnSum d L) L 6 = 10 ∨
           Q (columnSum d L) L 6 = 11 ∨ Q (columnSum d L) L 6 = 14 ∨
           Q (columnSum d L) L 6 = 15))))) := by
  intro hUfour hUfive
  have hBoundary :=
    OuterElevenTenNinthCarryBoundary.actual196_0001000_ten_ninth_carry_boundary
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  have hLeight : 8 ≤ L := by
    rcases hBoundary with hsmall | hlarge
    · rw [hUfour] at hsmall
      omega
    · exact hlarge.2.1
  have hLseven : 7 ≤ L := Nat.le_trans (by decide : 7 ≤ 8) hLeight
  have hres := OuterElevenActual196Residual.actual196_0001000_residual
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
  have hprefix : 4 ≤ L ∧ columnSum d L 0 = 1 ∧
      columnSum d L 1 = 7 ∧ columnSum d L 2 = 15 := by
    rcases hres with hzero | htwo | hnine
    · exact False.elim ((by decide : (0 : Nat) ≠ 2) (hzero.1.symm.trans hQone))
    · obtain ⟨_, hLfour, hUzero, hUone, hUtwo, _⟩ := htwo
      exact ⟨hLfour, hUzero, hUone, hUtwo⟩
    · exact False.elim ((by decide : (9 : Nat) ≠ 2) (hnine.symm.trans hQone))
  obtain ⟨_hLfour, hUzero, hUone, hUtwo⟩ := hprefix
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  let n := orbit 196 t
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step n) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow n d L hcan hcU
  have hcanR : Canonical (step (step n)) (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step n) (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step n)))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step n))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hsmall :
      ∀ i, i < L + 1 →
        nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
          (L + 1)) (L + 1) i ≤ 9 := by
    have h := canonical_growth_three_small
      (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L
      hcanQ
      (by rw [← hQrow]; exact hg)
      (by rw [← hQrow]; exact h0)
      (by rw [← hQrow]; exact h1)
      (by rw [← hQrow]; exact h2)
      hpal7
    simpa only [← hQrow] using h
  have hmodel := physical_seven_boundary (columnSum d L) L hU hLseven
    hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree hUfour hUfive
  simpa only [NineSeventhSupport, readSeven] using hmodel

#print axioms actual196_0001000_ten_ninth_nine_seventh

end P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineSeventh
