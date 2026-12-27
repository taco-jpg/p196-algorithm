import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthCarryBoundary

/-!
SOURCE_ONLY_UNCOMPILED. Conditional exclusion of the SAME actual196
U4=9, U5=9, U6=6 branch. Two canonical growing predecessors force
U7≤15; the SAME six future transitions and terminal-small consequence
of the original palindrome assumption force U7≥17.
No additional public age, width, witness or physical-word assumption.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineNotSix

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private structure Eight where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat

private theorem eight_ext (p q : Eight)
    (h0 : p.c0 = q.c0)
    (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4)
    (h5 : p.c5 = q.c5)
    (h6 : p.c6 = q.c6)
    (h7 : p.c7 = q.c7) : p = q := by
  cases p
  cases q
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  rfl

private def readEight (q : Nat → Nat) : Eight :=
  ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7⟩

private def seedEight (z : Nat) : Eight := ⟨1, 7, 15, 10, 9, 9, 6, z⟩

private def lowEight (p : Eight) : Eight :=
  let l0 := 0
  let l1 := (p.c0 + l0) / 10
  let l2 := (p.c1 + l1) / 10
  let l3 := (p.c2 + l2) / 10
  let l4 := (p.c3 + l3) / 10
  let l5 := (p.c4 + l4) / 10
  let l6 := (p.c5 + l5) / 10
  let l7 := (p.c6 + l6) / 10
  ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩

private def highEight (p : Eight) (a : Nat) : Eight :=
  let h7 := (p.c7 + a) / 10
  let h6 := (p.c6 + h7) / 10
  let h5 := (p.c5 + h6) / 10
  let h4 := (p.c4 + h5) / 10
  let h3 := (p.c3 + h4) / 10
  let h2 := (p.c2 + h3) / 10
  let h1 := (p.c1 + h2) / 10
  let h0 := (p.c0 + h1) / 10
  ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private def ngEight (p : Eight) (a : Nat) : Eight :=
  let l := lowEight p
  let h := highEight p a
  ⟨(p.c0 + l.c0) % 10 + (p.c0 + h.c1) % 10, (p.c1 + l.c1) % 10 + (p.c1 + h.c2) % 10, (p.c2 + l.c2) % 10 + (p.c2 + h.c3) % 10, (p.c3 + l.c3) % 10 + (p.c3 + h.c4) % 10, (p.c4 + l.c4) % 10 + (p.c4 + h.c5) % 10, (p.c5 + l.c5) % 10 + (p.c5 + h.c6) % 10, (p.c6 + l.c6) % 10 + (p.c6 + h.c7) % 10, (p.c7 + l.c7) % 10 + (p.c7 + a) % 10⟩

private def gEight (p : Eight) (a : Nat) : Eight :=
  let l := lowEight p
  let h := highEight p a
  ⟨(p.c0 + l.c0) % 10 + 1, (p.c1 + l.c1) % 10 + (p.c0 + h.c1) % 10, (p.c2 + l.c2) % 10 + (p.c1 + h.c2) % 10, (p.c3 + l.c3) % 10 + (p.c2 + h.c3) % 10, (p.c4 + l.c4) % 10 + (p.c3 + h.c4) % 10, (p.c5 + l.c5) % 10 + (p.c4 + h.c5) % 10, (p.c6 + l.c6) % 10 + (p.c5 + h.c6) % 10, (p.c7 + l.c7) % 10 + (p.c6 + h.c7) % 10⟩

private abbrev SmallEight (p : Eight) : Prop :=
  p.c0 ≤ 9 ∧ p.c1 ≤ 9 ∧ p.c2 ≤ 9 ∧ p.c3 ≤ 9 ∧ p.c4 ≤ 9 ∧ p.c5 ≤ 9 ∧ p.c6 ≤ 9 ∧ p.c7 ≤ 9

private theorem finite_six_next_lower :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      let q := ngEight (ngEight (ngEight (seedEight z.val) a.val) b.val) c.val
      SmallEight (ngEight (ngEight (gEight q d.val) e.val) f.val) →
      17 ≤ z.val := by
  dbg_trace "P196_NINE_SIX_STAGE: finite_start"
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty]
  repeat' apply And.intro
  all_goals decide
  dbg_trace "P196_NINE_SIX_STAGE: finite_end"

private theorem lowEight_actual (q : Nat → Nat) :
    lowEight (readEight q) =
      ⟨carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7⟩ := by
  rfl

private theorem highEight_actual (q : Nat → Nat) (L : Nat)
    (hL : 8 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    highEight (readEight q) (carry q (L - 8)) =
      ⟨carry q L, carry q (L - 1), carry q (L - 2), carry q (L - 3), carry q (L - 4), carry q (L - 5), carry q (L - 6), carry q (L - 7)⟩ := by
  have h0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hs).2
  have h1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hs).2
  have h2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hs).2
  have h3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hs).2
  have h4 : carry q (L - 4) =
      (q 4 + carry q (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hs).2
  have h5 : carry q (L - 5) =
      (q 5 + carry q (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hs).2
  have h6 : carry q (L - 6) =
      (q 6 + carry q (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hs).2
  have h7 : carry q (L - 7) =
      (q 7 + carry q (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) hs).2
  apply eight_ext <;> simp only [highEight, readEight, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem ngEight_actual (q : Nat → Nat) (L : Nat)
    (hL : 8 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readEight (nextColumns q L) = ngEight (readEight q) (carry q (L - 8)) := by
  have hl := lowEight_actual q
  have hh := highEight_actual q L hL hs
  apply eight_ext
  · change nextColumns q L 0 =
      (q 0 + (lowEight (readEight q)).c0) % 10 +
      (q 0 + (highEight (readEight q) (carry q (L - 8))).c1) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hs hc
  · change nextColumns q L 1 =
      (q 1 + (lowEight (readEight q)).c1) % 10 +
      (q 1 + (highEight (readEight q) (carry q (L - 8))).c2) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hs hc
  · change nextColumns q L 2 =
      (q 2 + (lowEight (readEight q)).c2) % 10 +
      (q 2 + (highEight (readEight q) (carry q (L - 8))).c3) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hs hc
  · change nextColumns q L 3 =
      (q 3 + (lowEight (readEight q)).c3) % 10 +
      (q 3 + (highEight (readEight q) (carry q (L - 8))).c4) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hs hc
  · change nextColumns q L 4 =
      (q 4 + (lowEight (readEight q)).c4) % 10 +
      (q 4 + (highEight (readEight q) (carry q (L - 8))).c5) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hs hc
  · change nextColumns q L 5 =
      (q 5 + (lowEight (readEight q)).c5) % 10 +
      (q 5 + (highEight (readEight q) (carry q (L - 8))).c6) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hs hc
  · change nextColumns q L 6 =
      (q 6 + (lowEight (readEight q)).c6) % 10 +
      (q 6 + (highEight (readEight q) (carry q (L - 8))).c7) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hs hc
  · change nextColumns q L 7 =
      (q 7 + (lowEight (readEight q)).c7) % 10 +
      (q 7 + carry q (L - 8)) % 10
    rw [hl]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) hs hc

private theorem gEight_actual (q : Nat → Nat) (L : Nat)
    (hL : 8 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 1) :
    readEight (nextColumns q L) = gEight (readEight q) (carry q (L - 8)) := by
  have hl := lowEight_actual q
  have hh := highEight_actual q L hL hs
  apply eight_ext
  · change nextColumns q L 0 =
      (q 0 + (lowEight (readEight q)).c0) % 10 + 1
    rw [hl]
    simpa only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, hc] using
      folded_emission_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hc
  · change nextColumns q L 1 =
      (q 1 + (lowEight (readEight q)).c1) % 10 +
      (q 0 + (highEight (readEight q) (carry q (L - 8))).c1) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 0
      (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hs
    have he := folded_emission_overflow q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 2 =
      (q 2 + (lowEight (readEight q)).c2) % 10 +
      (q 1 + (highEight (readEight q) (carry q (L - 8))).c2) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hs
    have he := folded_emission_overflow q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 3 =
      (q 3 + (lowEight (readEight q)).c3) % 10 +
      (q 2 + (highEight (readEight q) (carry q (L - 8))).c3) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hs
    have he := folded_emission_overflow q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 4 =
      (q 4 + (lowEight (readEight q)).c4) % 10 +
      (q 3 + (highEight (readEight q) (carry q (L - 8))).c4) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hs
    have he := folded_emission_overflow q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 5 =
      (q 5 + (lowEight (readEight q)).c5) % 10 +
      (q 4 + (highEight (readEight q) (carry q (L - 8))).c5) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hs
    have he := folded_emission_overflow q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 6 =
      (q 6 + (lowEight (readEight q)).c6) % 10 +
      (q 5 + (highEight (readEight q) (carry q (L - 8))).c6) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hs
    have he := folded_emission_overflow q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 7 =
      (q 7 + (lowEight (readEight q)).c7) % 10 +
      (q 6 + (highEight (readEight q) (carry q (L - 8))).c7) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hs
    have he := folded_emission_overflow q L 7
      (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he

private theorem physical_six_next_lower
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 8 ≤ L)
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
    (hUfive : U 5 = 9) (hUsix : U 6 = 6) :
    17 ≤ U 7 := by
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
  have hLg : 8 ≤ L + 1 := Nat.le_trans hL (Nat.le_succ L)
  let z : Fin 19 := ⟨U 7, Nat.lt_succ_of_le
    (hU.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL))⟩
  let a : Fin 2 := ⟨carry U (L - 8), Nat.lt_succ_of_le
    (carry_bounded U L hU.2.2.1 (L - 8) (Nat.sub_le L 8))⟩
  let b : Fin 2 := ⟨carry (T U L) (L - 8), Nat.lt_succ_of_le
    (carry_bounded (T U L) L hT.2.2.1 (L - 8) (Nat.sub_le L 8))⟩
  let c : Fin 2 := ⟨carry (R U L) (L - 8), Nat.lt_succ_of_le
    (carry_bounded (R U L) L hR.2.2.1 (L - 8) (Nat.sub_le L 8))⟩
  let d : Fin 2 := ⟨carry (Q U L) (L - 8), Nat.lt_succ_of_le
    (carry_bounded (Q U L) L hQad.2.2.1 (L - 8) (Nat.sub_le L 8))⟩
  let e : Fin 2 := ⟨carry B ((L + 1) - 8), Nat.lt_succ_of_le
    (carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 8)
      (Nat.sub_le (L + 1) 8))⟩
  let f : Fin 2 := ⟨carry C ((L + 1) - 8), Nat.lt_succ_of_le
    (carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 8)
      (Nat.sub_le (L + 1) 8))⟩
  have hseed : readEight U = seedEight z.val := by
    apply eight_ext
    · exact hUzero
    · exact hUone
    · exact hUtwo
    · exact hUthree
    · exact hUfour
    · exact hUfive
    · exact hUsix
    · rfl
  have hTread := ngEight_actual U L hL hU.2.2.2.1 hcU
  change readEight (T U L) = ngEight (readEight U) a.val at hTread
  rw [hseed] at hTread
  have hRread := ngEight_actual (T U L) L hL hT.2.2.2.1 hcT
  change readEight (R U L) = ngEight (readEight (T U L)) b.val at hRread
  rw [hTread] at hRread
  have hQread := ngEight_actual (R U L) L hL hR.2.2.2.1 hcR
  change readEight (Q U L) = ngEight (readEight (R U L)) c.val at hQread
  rw [hRread] at hQread
  have hBread := gEight_actual (Q U L) L hL hQad.2.2.2.1 hg
  change readEight B = gEight (readEight (Q U L)) d.val at hBread
  rw [hQread] at hBread
  have hCread := ngEight_actual B (L + 1) hLg hB.2.2.2.1 h0
  change readEight C = ngEight (readEight B) e.val at hCread
  rw [hBread] at hCread
  have hDread := ngEight_actual C (L + 1) hLg hC.2.2.2.1 h1
  change readEight D = ngEight (readEight C) f.val at hDread
  rw [hCread] at hDread
  have hDsmall : SmallEight (readEight D) := by
    exact ⟨hsmall 0 (Nat.lt_of_lt_of_le (by decide : 0 < 8) hLg),
      hsmall 1 (Nat.lt_of_lt_of_le (by decide : 1 < 8) hLg),
      hsmall 2 (Nat.lt_of_lt_of_le (by decide : 2 < 8) hLg),
      hsmall 3 (Nat.lt_of_lt_of_le (by decide : 3 < 8) hLg),
      hsmall 4 (Nat.lt_of_lt_of_le (by decide : 4 < 8) hLg),
      hsmall 5 (Nat.lt_of_lt_of_le (by decide : 5 < 8) hLg),
      hsmall 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) hLg),
      hsmall 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hLg)⟩
  rw [hDread] at hDsmall
  exact finite_six_next_lower z a b c d e f hDsmall

private theorem six_or_seven (L : Nat) (h : 6 ≤ L) : L = 6 ∨ 7 ≤ L := by
  omega

private theorem second_predecessor_index (t : Nat) (ht : 5 ≤ t) :
    t - 2 + 1 = t - 1 := by
  omega

private theorem actual_width_six_age
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 6 ≤ L) : 5 ≤ t := by
  obtain ⟨f, N, hf, _hlower, hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hwidth, _hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) f d N L hf hcan
  omega

private theorem grand_width_seven
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 6 ≤ V)
    (hAone : A 1 = 16) (hAfour : A 4 = 7) : 7 ≤ V := by
  rcases six_or_seven V hV with hV6 | hV7
  · have hs := hA.2.2.2.1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 6) hV)
    have h14 : A 1 = A 4 := by simpa only [hV6] using hs
    exact False.elim ((by decide : (16 : Nat) ≠ 7)
      (hAone.symm.trans (h14.trans hAfour)))
  · exact hV7

private theorem seven_delayed_lower (z a : Nat) (ha : a ≤ 1) :
    7 ≤ (z + 0) % 10 + (7 + a) % 10 := by
  omega

private theorem grand_incoming_fifth_lower
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hg : carry A V = 1) (hAfour : A 4 = 7)
    (hAlow5 : carry A 5 = 0) :
    7 ≤ nextColumns A V 5 := by
  have hi4 : 4 < V := Nat.lt_of_lt_of_le (by decide : 4 < 7) hV
  have hi5 : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hV
  have hindex4 : V - 1 - 4 = V - 5 := Nat.sub_sub V 1 4
  have hDelay := folded_delay_update A V 4 hi4 hA.2.2.2.1
  have hDelay' : extended A V (V - 5) =
      (7 + carry A (V - 5)) % 10 := by
    simpa only [hindex4, hAfour] using hDelay
  have hEmit := folded_emission_overflow A V 5 hi5 hg
  rw [hAlow5, hDelay'] at hEmit
  rw [hEmit]
  exact seven_delayed_lower (A 5) (carry A (V - 5))
    (carry_bounded A V hA.2.2.1 (V - 5) (Nat.sub_le V 5))

private theorem first_five_coordinates (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4] = [a, b, c, d, e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  have h0 := List.cons.inj h
  have h1 := List.cons.inj h0.2
  have h2 := List.cons.inj h1.2
  have h3 := List.cons.inj h2.2
  have h4 := List.cons.inj h3.2
  exact ⟨h0.1, h1.1, h2.1, h3.1, h4.1⟩

private theorem incoming_nine_forces_ten
    (z v u a : Nat) (hz : z ≤ 18) (hv : v ≤ 1) (hl : 7 ≤ z)
    (hu : u = (z + 1) / 10) (ha : a = (z + v) / 10)
    (he : 9 + 10 * (u + 1) = z + 18 + a) :
    z = 10 ∧ u = 1 ∧ a = 1 := by
  have hu_cases : u = 0 ∨ u = 1 := by omega
  have ha_cases : a = 0 ∨ a = 1 := by omega
  rcases hu_cases with rfl | rfl <;>
    rcases ha_cases with rfl | rfl <;> omega

private theorem incoming_ten_from_seven
    (z v u a : Nat) (hz : z ≤ 18) (hv : v ≤ 1)
    (hu : u = z / 10) (ha : a = (z + v) / 10)
    (he : 10 + 10 * u = z + 7 + a) :
    z = 3 ∨ z = 12 := by
  have hu_cases : u = 0 ∨ u = 1 := by omega
  have ha_cases : a = 0 ∨ a = 1 := by omega
  rcases hu_cases with rfl | rfl <;>
    rcases ha_cases with rfl | rfl <;> omega

private theorem delayed_three_or_twelve (z v : Nat)
    (hz : z = 3 ∨ z = 12) (hv : v ≤ 1) :
    (z + v) % 10 ≤ 4 := by
  rcases hz with rfl | rfl <;> omega

private theorem delayed_sum_thirteen (z w v : Nat) (hv : v ≤ 4) :
    (z + w) % 10 + v ≤ 13 := by
  omega

private theorem six_requires_five (z v : Nat)
    (hz : z ≤ 13) (hv : v ≤ 1)
    (he : 6 = (z + 1) % 10 + (z + v) / 10) : z = 5 := by
  have hv_cases : v = 0 ∨ v = 1 := by omega
  rcases hv_cases with rfl | rfl <;> omega

private theorem delayed_five_upper (z w v : Nat) (hv : v ≤ 1) :
    (z + w) % 10 + (5 + v) % 10 ≤ 15 := by
  omega

private theorem incoming_nine_seventh_data
    (P : Nat → Nat) (W : Nat) (hP : Admissible W P) (hW : 7 ≤ W)
    (hg : carry P W = 1) (hPfour : P 4 = 17)
    (hPlow5 : carry P 5 = 1) (hPhigh4 : carry P (W - 4) = 1)
    (hCurrentFive : nextColumns P W 5 = 9) (hPfiveLower : 7 ≤ P 5) :
    P 5 = 10 ∧ carry P 6 = 1 ∧
      nextColumns P W 6 = (P 6 + 1) % 10 + carry P (W - 6) := by
  have hi5 : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW
  have hi6 : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hW
  have hindex4 : W - 5 + 1 = W - 4 := by omega
  have hindex5 : W - 1 - 5 = W - 6 := Nat.sub_sub W 1 5
  have hEq := next_column_overflow_interior P W 5
    (by decide) hi5 hP.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hindex4,
    hCurrentFive, hPfour, hPlow5, hPhigh4] at hEq
  have hEq' :
      9 + 10 * (carry P 6 + 1) =
        P 5 + 18 + carry P (W - 5) := by
    simpa only [Nat.add_assoc (P 5) 17 1] using hEq
  have hLow6 : carry P 6 = (P 5 + 1) / 10 := by
    change (P 5 + carry P 5) / 10 = (P 5 + 1) / 10
    rw [hPlow5]
  have hHigh5 := (folded_carry_transition P W 5 hi5 hP.2.2.2.1).2
  rw [hindex5] at hHigh5
  have hHigh6Bound :=
    carry_bounded P W hP.2.2.1 (W - 6) (Nat.sub_le W 6)
  obtain ⟨hPfive, hPlow6, _hPhigh5⟩ :=
    incoming_nine_forces_ten (P 5) (carry P (W - 6))
      (carry P 6) (carry P (W - 5))
      (hP.2.2.1 5 hi5) hHigh6Bound hPfiveLower hLow6 hHigh5 hEq'
  have hDelay := folded_delay_update P W 5 hi5 hP.2.2.2.1
  rw [hindex5, hPfive] at hDelay
  have hMod : (10 + carry P (W - 6)) % 10 = carry P (W - 6) := by
    omega
  rw [hMod] at hDelay
  have hEmit := folded_emission_overflow P W 6 hi6 hg
  rw [hPlow6, hDelay] at hEmit
  exact ⟨hPfive, hPlow6, hEmit⟩

private theorem grand_incoming_ten_seventh_bound
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hg : carry A V = 1) (hAfour : A 4 = 7)
    (hAlow5 : carry A 5 = 0) (hAhigh4 : carry A (V - 4) = 0)
    (hCurrentFive : nextColumns A V 5 = 10) :
    nextColumns A V 6 ≤ 13 := by
  have hi5 : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hV
  have hi6 : 6 < V := Nat.lt_of_lt_of_le (by decide : 6 < 7) hV
  have hindex4 : V - 5 + 1 = V - 4 := by omega
  have hindex5 : V - 1 - 5 = V - 6 := Nat.sub_sub V 1 5
  have hEq := next_column_overflow_interior A V 5
    (by decide) hi5 hA.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hindex4,
    hCurrentFive, hAfour, hAlow5, hAhigh4] at hEq
  have hEq' : 10 + 10 * carry A 6 = A 5 + 7 + carry A (V - 5) := by
    simpa only [Nat.add_zero] using hEq
  have hLow6 : carry A 6 = A 5 / 10 := by
    change (A 5 + carry A 5) / 10 = A 5 / 10
    rw [hAlow5, Nat.add_zero]
  have hHigh5 := (folded_carry_transition A V 5 hi5 hA.2.2.2.1).2
  rw [hindex5] at hHigh5
  have hHigh6Bound :=
    carry_bounded A V hA.2.2.1 (V - 6) (Nat.sub_le V 6)
  have hAfive := incoming_ten_from_seven (A 5) (carry A (V - 6))
    (carry A 6) (carry A (V - 5))
    (hA.2.2.1 5 hi5) hHigh6Bound hLow6 hHigh5 hEq'
  have hDelay := folded_delay_update A V 5 hi5 hA.2.2.2.1
  have hDelay' : extended A V (V - 6) = (A 5 + carry A (V - 6)) % 10 := by
    simpa only [hindex5] using hDelay
  have hDelayBound : extended A V (V - 6) ≤ 4 := by
    rw [hDelay']
    exact delayed_three_or_twelve _ _ hAfive hHigh6Bound
  have hEmit := folded_emission_overflow A V 6 hi6 hg
  rw [hEmit]
  exact delayed_sum_thirteen (A 6) (carry A 6) (extended A V (V - 6)) hDelayBound

private theorem same_two_growing_six_upper
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 6 ≤ V) (hW : 7 ≤ W) (hWV : W = V + 1) (_hLW : L = W + 1)
    (hAone : A 1 = 16) (hAfour : A 4 = 7) (hPfour : P 4 = 17)
    (hgA : carry A V = 1) (hgP : carry P W = 1)
    (hAlow5 : carry A 5 = 0) (hAhigh4 : carry A (V - 4) = 0)
    (hPlow5 : carry P 5 = 1) (hPhigh4 : carry P (W - 4) = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hUfive : U 5 = 9) (hUsix : U 6 = 6) :
    U 7 ≤ 15 := by
  have hVseven := grand_width_seven A V hA hV hAone hAfour
  have hWeight : 8 ≤ W := by omega
  have hi5A : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hVseven
  have hi6A : 6 < V := Nat.lt_of_lt_of_le (by decide : 6 < 7) hVseven
  have hi5P : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 8) hWeight
  have hi6P : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 8) hWeight
  have hi7P : 7 < W := Nat.lt_of_lt_of_le (by decide : 7 < 8) hWeight
  have hAPfive := hAP 5 (Nat.lt_trans hi5A (Nat.lt_succ_self V))
  have hAPsix := hAP 6 (Nat.lt_trans hi6A (Nat.lt_succ_self V))
  have hPUfive := hPU 5 (Nat.lt_trans hi5P (Nat.lt_succ_self W))
  have hPUsix := hPU 6 (Nat.lt_trans hi6P (Nat.lt_succ_self W))
  have hPfiveLower : 7 ≤ P 5 := by
    rw [← hAPfive]
    exact grand_incoming_fifth_lower A V hA hVseven hgA hAfour hAlow5
  obtain ⟨hPfive, _hPlow6, hPemit6⟩ :=
    incoming_nine_seventh_data P W hP hW hgP hPfour hPlow5 hPhigh4
      (hPUfive.trans hUfive) hPfiveLower
  have hPsixUpper : P 6 ≤ 13 := by
    rw [← hAPsix]
    exact grand_incoming_ten_seventh_bound A V hA hVseven
      hgA hAfour hAlow5 hAhigh4 (hAPfive.trans hPfive)
  have hPhigh7Bound := carry_bounded P W hP.2.2.1 (W - 7) (Nat.sub_le W 7)
  have hPtrans6 := (folded_carry_transition P W 6 hi6P hP.2.2.2.1).2
  rw [show W - 1 - 6 = W - 7 from Nat.sub_sub W 1 6] at hPtrans6
  have hUsixEq : 6 = (P 6 + 1) % 10 + (P 6 + carry P (W - 7)) / 10 := by
    rw [← hPtrans6]
    exact hUsix.symm.trans (hPUsix.symm.trans hPemit6)
  have hPsix : P 6 = 5 := six_requires_five _ _ hPsixUpper hPhigh7Bound hUsixEq
  have hDelay := folded_delay_update P W 6 hi6P hP.2.2.2.1
  have hDelay' : extended P W (W - 7) = (5 + carry P (W - 7)) % 10 := by
    simpa only [show W - 1 - 6 = W - 7 from Nat.sub_sub W 1 6, hPsix] using hDelay
  have hEmit := folded_emission_overflow P W 7 hi7P hgP
  rw [hDelay'] at hEmit
  have hPUSeven := hPU 7 (Nat.lt_trans hi7P (Nat.lt_succ_self W))
  rw [← hPUSeven, hEmit]
  exact delayed_five_upper (P 7) (carry P 7) (carry P (W - 7)) hPhigh7Bound

private theorem canonical_two_growing_six_upper
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hLsix : 6 ≤ L)
    (hUzero : columnSum d L 0 = 1) (hUone : columnSum d L 1 = 7)
    (hUtwo : columnSum d L 2 = 15) (hUthree : columnSum d L 3 = 10)
    (hUfour : columnSum d L 4 = 9) (hUfive : columnSum d L 5 = 9)
    (hUsix : columnSum d L 6 = 6) :
    columnSum d L 7 ≤ 15 := by
  obtain ⟨p, W, hp⟩ := canonical_exists
    (orbit 196 (t - 1)) (orbit_positive 196 (by decide) (t - 1))
  obtain ⟨a, V, ha⟩ := canonical_exists
    (orbit 196 (t - 2)) (orbit_positive 196 (by decide) (t - 2))
  have hhistory := P196.Direct196Nongrowth.TenFifthSamePredecessors.actual196_history
    t a p d V W L 9 ha hp hcan hLsix (by decide) (by decide)
    (by simp only [hUzero, hUone, hUtwo, hUthree, hUfour])
  obtain ⟨hVsix, hWseven, hWV, hLW, hpredPrefix, hgrandPrefix,
    hgrandGrow, hpredGrow,
    _hGrandLow1, _hGrandLow2, _hGrandLow3, _hGrandLow4, hGrandLow5,
    _hGrandHigh1, _hGrandHigh2, _hGrandHigh3, hGrandHigh4,
    _hPredLow1, _hPredLow2, _hPredLow3, _hPredLow4, hPredLow5,
    _hPredHigh1, _hPredHigh2, _hPredHigh3, hPredHigh4⟩ := hhistory
  obtain ⟨_hA0, hA1, _hA2, _hA3, hA4⟩ :=
    first_five_coordinates (columnSum a V) 9 16 11 9 7 hgrandPrefix
  obtain ⟨_hP0, _hP1, _hP2, _hP3, hP4⟩ :=
    first_five_coordinates (columnSum p W) 10 6 9 1 17 hpredPrefix
  have hPredAd : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  have hGrandAd : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
  have htime : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have horbit := LychrelCertificates.orbit_add 196 (t - 1) 1
  rw [htime] at horbit
  have hstep : step (orbit 196 (t - 1)) = orbit 196 t := by
    change orbit (orbit 196 (t - 1)) 1 = orbit 196 t
    exact horbit.symm
  have htarget : Canonical (step (orbit 196 (t - 1))) d L := by
    rw [hstep]
    exact hcan
  have hnextCan :
      Canonical (step (orbit 196 (t - 1)))
        (extended (columnSum p W) W) (W + 1) :=
    canonical_next_overflow (orbit 196 (t - 1)) p W hp hpredGrow
  have hnextRow : nextColumns (columnSum p W) W =
      columnSum (extended (columnSum p W) W) (W + 1) := by
    funext i
    simp only [nextColumns, hpredGrow, Nat.one_ne_zero, if_false]
  obtain ⟨_hNextWidth, hNextColumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 (t - 1))) (extended (columnSum p W) W) d
      (W + 1) L hnextCan htarget
  have hPU : ∀ i, i < W + 1 →
      nextColumns (columnSum p W) W i = columnSum d L i := by
    intro i hi
    rw [hnextRow]
    exact hNextColumns i hi
  have hAge : 5 ≤ t := actual_width_six_age t d L hcan hLsix
  have htimeGrand := second_predecessor_index t hAge
  have horbitGrand := LychrelCertificates.orbit_add 196 (t - 2) 1
  rw [htimeGrand] at horbitGrand
  have hstepGrand : step (orbit 196 (t - 2)) = orbit 196 (t - 1) := by
    change orbit (orbit 196 (t - 2)) 1 = orbit 196 (t - 1)
    exact horbitGrand.symm
  have htargetGrand : Canonical (step (orbit 196 (t - 2))) p W := by
    rw [hstepGrand]
    exact hp
  have hnextCanGrand :
      Canonical (step (orbit 196 (t - 2)))
        (extended (columnSum a V) V) (V + 1) :=
    canonical_next_overflow (orbit 196 (t - 2)) a V ha hgrandGrow
  have hnextRowGrand : nextColumns (columnSum a V) V =
      columnSum (extended (columnSum a V) V) (V + 1) := by
    funext i
    simp only [nextColumns, hgrandGrow, Nat.one_ne_zero, if_false]
  obtain ⟨_hNextWidthGrand, hNextColumnsGrand⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 (t - 2))) (extended (columnSum a V) V) p
      (V + 1) W hnextCanGrand htargetGrand
  have hAP : ∀ i, i < V + 1 →
      nextColumns (columnSum a V) V i = columnSum p W i := by
    intro i hi
    rw [hnextRowGrand]
    exact hNextColumnsGrand i hi
  exact same_two_growing_six_upper (columnSum a V) (columnSum p W)
    (columnSum d L) V W L hGrandAd hPredAd hVsix hWseven hWV hLW
    hA1 hA4 hP4 hgrandGrow hpredGrow
    hGrandLow5 hGrandHigh4 hPredLow5 hPredHigh4 hAP hPU hUfive hUsix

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

theorem actual196_0001000_ten_ninth_nine_not_six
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
    columnSum d L 4 = 9 → columnSum d L 5 = 9 → columnSum d L 6 ≠ 6 := by
  intro hUfour hUfive hUsix
  have hBoundary :=
    OuterElevenTenNinthCarryBoundary.actual196_0001000_ten_ninth_carry_boundary
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  have hLeight : 8 ≤ L := by
    rcases hBoundary with hsmall | hlarge
    · rw [hUfour] at hsmall
      omega
    · exact hlarge.2.1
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
  have hUpper : columnSum d L 7 ≤ 15 :=
    canonical_two_growing_six_upper t ht d L hcan
      (Nat.le_trans (by decide : 6 ≤ 8) hLeight)
      hUzero hUone hUtwo hUthree hUfour hUfive hUsix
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
  have hLower : 17 ≤ columnSum d L 7 :=
    physical_six_next_lower (columnSum d L) L hU hLeight
      hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree hUfour hUfive hUsix
  exact (by decide : ¬ (17 : Nat) ≤ 15) (Nat.le_trans hLower hUpper)

#print axioms actual196_0001000_ten_ninth_nine_not_six

end P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineNotSix
