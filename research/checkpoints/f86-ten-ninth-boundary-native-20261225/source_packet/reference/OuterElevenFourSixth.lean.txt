import P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual

/-! SOURCE_ONLY_UNCOMPILED.
The sixth-column boundary of the SAME actual196 0001000 history when
Q1=2, U3=11 and U4=4. Every finite boundary bit below is supplied by an
actual carry. The finite certificate is necessary, not a whole-word witness.
No upper/lower/fourteen consumer or new predecessor history is imported.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenFourSixth

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private structure Six where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat

private theorem six_ext (p q : Six)
    (h0 : p.c0 = q.c0) (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2) (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4) (h5 : p.c5 = q.c5) : p = q := by
  cases p
  cases q
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  rfl

private def readSix (q : Nat → Nat) : Six :=
  ⟨q 0, q 1, q 2, q 3, q 4, q 5⟩

private def seedSix (x : Nat) : Six := ⟨1, 7, 15, 11, 4, x⟩

private def lowSix (p : Six) : Six :=
  let l0 := 0
  let l1 := (p.c0 + l0) / 10
  let l2 := (p.c1 + l1) / 10
  let l3 := (p.c2 + l2) / 10
  let l4 := (p.c3 + l3) / 10
  let l5 := (p.c4 + l4) / 10
  ⟨l0, l1, l2, l3, l4, l5⟩

private def highSix (p : Six) (a : Nat) : Six :=
  let h5 := (p.c5 + a) / 10
  let h4 := (p.c4 + h5) / 10
  let h3 := (p.c3 + h4) / 10
  let h2 := (p.c2 + h3) / 10
  let h1 := (p.c1 + h2) / 10
  let h0 := (p.c0 + h1) / 10
  ⟨h0, h1, h2, h3, h4, h5⟩

private def ngSix (p : Six) (a : Nat) : Six :=
  let l := lowSix p
  let h := highSix p a
  ⟨(p.c0 + l.c0) % 10 + (p.c0 + h.c1) % 10,
   (p.c1 + l.c1) % 10 + (p.c1 + h.c2) % 10,
   (p.c2 + l.c2) % 10 + (p.c2 + h.c3) % 10,
   (p.c3 + l.c3) % 10 + (p.c3 + h.c4) % 10,
   (p.c4 + l.c4) % 10 + (p.c4 + h.c5) % 10,
   (p.c5 + l.c5) % 10 + (p.c5 + a) % 10⟩

private def gSix (p : Six) (a : Nat) : Six :=
  let l := lowSix p
  let h := highSix p a
  ⟨(p.c0 + l.c0) % 10 + 1,
   (p.c1 + l.c1) % 10 + (p.c0 + h.c1) % 10,
   (p.c2 + l.c2) % 10 + (p.c1 + h.c2) % 10,
   (p.c3 + l.c3) % 10 + (p.c2 + h.c3) % 10,
   (p.c4 + l.c4) % 10 + (p.c3 + h.c4) % 10,
   (p.c5 + l.c5) % 10 + (p.c4 + h.c5) % 10⟩

private abbrev SmallSix (p : Six) : Prop :=
  p.c0 ≤ 9 ∧ p.c1 ≤ 9 ∧ p.c2 ≤ 9 ∧
  p.c3 ≤ 9 ∧ p.c4 ≤ 9 ∧ p.c5 ≤ 9

/-- Exactly 19 * 2^6 assignments, checked by the ordinary kernel decision
procedure. The full word and all six actual boundary carries are supplied
separately by the physical bridge. -/
private theorem finite_six_certificate :
    ∀ (x : Fin 19) (a b c d e f : Fin 2),
      let q := ngSix (ngSix (ngSix (seedSix x.val) a.val) b.val) c.val
      SmallSix (ngSix (ngSix (gSix q d.val) e.val) f.val) →
      5 ≤ x.val ∧ x.val ≤ 7 ∧ q.c3 = 16 ∧ q.c4 = 18 := by
  decide

private theorem lowSix_actual (q : Nat → Nat) :
    lowSix (readSix q) =
      ⟨carry q 0, carry q 1, carry q 2,
       carry q 3, carry q 4, carry q 5⟩ := by
  rfl

private theorem highSix_actual (q : Nat → Nat) (L : Nat)
    (hL : 6 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    highSix (readSix q) (carry q (L - 6)) =
      ⟨carry q L, carry q (L - 1), carry q (L - 2),
       carry q (L - 3), carry q (L - 4), carry q (L - 5)⟩ := by
  have h0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 6) hL) hs).2
  have h1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL) hs).2
  have h2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL) hs).2
  have h3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL) hs).2
  have h4 : carry q (L - 4) =
      (q 4 + carry q (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL) hs).2
  have h5 : carry q (L - 5) =
      (q 5 + carry q (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL) hs).2
  apply six_ext <;> simp only [highSix, readSix, h0, h1, h2, h3, h4, h5]

private theorem ngSix_actual (q : Nat → Nat) (L : Nat)
    (hL : 6 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readSix (nextColumns q L) = ngSix (readSix q) (carry q (L - 6)) := by
  have hl := lowSix_actual q
  have hh := highSix_actual q L hL hs
  apply six_ext
  · change nextColumns q L 0 =
      (q 0 + (lowSix (readSix q)).c0) % 10 +
      (q 0 + (highSix (readSix q) (carry q (L - 6))).c1) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 6) hL) hs hc
  · change nextColumns q L 1 =
      (q 1 + (lowSix (readSix q)).c1) % 10 +
      (q 1 + (highSix (readSix q) (carry q (L - 6))).c2) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL) hs hc
  · change nextColumns q L 2 =
      (q 2 + (lowSix (readSix q)).c2) % 10 +
      (q 2 + (highSix (readSix q) (carry q (L - 6))).c3) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL) hs hc
  · change nextColumns q L 3 =
      (q 3 + (lowSix (readSix q)).c3) % 10 +
      (q 3 + (highSix (readSix q) (carry q (L - 6))).c4) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL) hs hc
  · change nextColumns q L 4 =
      (q 4 + (lowSix (readSix q)).c4) % 10 +
      (q 4 + (highSix (readSix q) (carry q (L - 6))).c5) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL) hs hc
  · change nextColumns q L 5 =
      (q 5 + (lowSix (readSix q)).c5) % 10 +
      (q 5 + carry q (L - 6)) % 10
    rw [hl]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL) hs hc

private theorem gSix_actual (q : Nat → Nat) (L : Nat)
    (hL : 6 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 1) :
    readSix (nextColumns q L) = gSix (readSix q) (carry q (L - 6)) := by
  have hl := lowSix_actual q
  have hh := highSix_actual q L hL hs
  apply six_ext
  · change nextColumns q L 0 =
      (q 0 + (lowSix (readSix q)).c0) % 10 + 1
    rw [hl]
    simpa only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, hc] using
      folded_emission_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 6) hL) hc
  · change nextColumns q L 1 =
      (q 1 + (lowSix (readSix q)).c1) % 10 +
      (q 0 + (highSix (readSix q) (carry q (L - 6))).c1) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 0
      (Nat.lt_of_lt_of_le (by decide : 0 < 6) hL) hs
    have he := folded_emission_overflow q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 2 =
      (q 2 + (lowSix (readSix q)).c2) % 10 +
      (q 1 + (highSix (readSix q) (carry q (L - 6))).c2) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 6) hL) hs
    have he := folded_emission_overflow q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 3 =
      (q 3 + (lowSix (readSix q)).c3) % 10 +
      (q 2 + (highSix (readSix q) (carry q (L - 6))).c3) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 6) hL) hs
    have he := folded_emission_overflow q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 4 =
      (q 4 + (lowSix (readSix q)).c4) % 10 +
      (q 3 + (highSix (readSix q) (carry q (L - 6))).c4) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 6) hL) hs
    have he := folded_emission_overflow q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 5 =
      (q 5 + (lowSix (readSix q)).c5) % 10 +
      (q 4 + (highSix (readSix q) (carry q (L - 6))).c5) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 6) hL) hs
    have he := folded_emission_overflow q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he

/-- The six finite boundary bits are the original reflected carries of
U, T, R, Q, B and C. The two later words have the actual grown width L+1. -/
private theorem physical_six_boundary
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 6 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hg : carry (Q U L) L = 1)
    (h0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) i ≤ 9)
    (hUzero : U 0 = 1) (hUone : U 1 = 7) (hUtwo : U 2 = 15)
    (hUthree : U 3 = 11) (hUfour : U 4 = 4) :
    5 ≤ U 5 ∧ U 5 ≤ 7 ∧ Q U L 3 = 16 ∧ Q U L 4 = 18 := by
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
  have hLg : 6 ≤ L + 1 := Nat.le_trans hL (Nat.le_succ L)
  let x : Fin 19 := ⟨U 5, Nat.lt_succ_of_le
    (hU.2.2.1 5 (Nat.lt_of_lt_of_le (by decide : 5 < 6) hL))⟩
  let a : Fin 2 := ⟨carry U (L - 6), Nat.lt_succ_of_le
    (carry_bounded U L hU.2.2.1 (L - 6) (Nat.sub_le L 6))⟩
  let b : Fin 2 := ⟨carry (T U L) (L - 6), Nat.lt_succ_of_le
    (carry_bounded (T U L) L hT.2.2.1 (L - 6) (Nat.sub_le L 6))⟩
  let c : Fin 2 := ⟨carry (R U L) (L - 6), Nat.lt_succ_of_le
    (carry_bounded (R U L) L hR.2.2.1 (L - 6) (Nat.sub_le L 6))⟩
  let d : Fin 2 := ⟨carry (Q U L) (L - 6), Nat.lt_succ_of_le
    (carry_bounded (Q U L) L hQad.2.2.1 (L - 6) (Nat.sub_le L 6))⟩
  let e : Fin 2 := ⟨carry B ((L + 1) - 6), Nat.lt_succ_of_le
    (carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 6)
      (Nat.sub_le (L + 1) 6))⟩
  let f : Fin 2 := ⟨carry C ((L + 1) - 6), Nat.lt_succ_of_le
    (carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 6)
      (Nat.sub_le (L + 1) 6))⟩
  have hseed : readSix U = seedSix x.val := by
    apply six_ext
    · exact hUzero
    · exact hUone
    · exact hUtwo
    · exact hUthree
    · exact hUfour
    · rfl
  have hTread := ngSix_actual U L hL hU.2.2.2.1 hcU
  change readSix (T U L) = ngSix (readSix U) a.val at hTread
  rw [hseed] at hTread
  have hRread := ngSix_actual (T U L) L hL hT.2.2.2.1 hcT
  change readSix (R U L) = ngSix (readSix (T U L)) b.val at hRread
  rw [hTread] at hRread
  have hQread := ngSix_actual (R U L) L hL hR.2.2.2.1 hcR
  change readSix (Q U L) = ngSix (readSix (R U L)) c.val at hQread
  rw [hRread] at hQread
  have hBread := gSix_actual (Q U L) L hL hQad.2.2.2.1 hg
  change readSix B = gSix (readSix (Q U L)) d.val at hBread
  rw [hQread] at hBread
  have hCread := ngSix_actual B (L + 1) hLg hB.2.2.2.1 h0
  change readSix C = ngSix (readSix B) e.val at hCread
  rw [hBread] at hCread
  have hDread := ngSix_actual C (L + 1) hLg hC.2.2.2.1 h1
  change readSix D = ngSix (readSix C) f.val at hDread
  rw [hCread] at hDread
  have hDsmall : SmallSix (readSix D) := by
    exact ⟨hsmall 0 (Nat.lt_of_lt_of_le (by decide : 0 < 6) hLg),
      hsmall 1 (Nat.lt_of_lt_of_le (by decide : 1 < 6) hLg),
      hsmall 2 (Nat.lt_of_lt_of_le (by decide : 2 < 6) hLg),
      hsmall 3 (Nat.lt_of_lt_of_le (by decide : 3 < 6) hLg),
      hsmall 4 (Nat.lt_of_lt_of_le (by decide : 4 < 6) hLg),
      hsmall 5 (Nat.lt_of_lt_of_le (by decide : 5 < 6) hLg)⟩
  rw [hDread] at hDsmall
  have hresult := finite_six_certificate x a b c d e f hDsmall
  exact ⟨hresult.1, hresult.2.1,
    (congrArg Six.c3 hQread).trans hresult.2.2.1,
    (congrArg Six.c4 hQread).trans hresult.2.2.2⟩

/-- The original growth followed by three nongrowth steps and the original
palindrome make D (the word before the last step) coefficientwise small. -/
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

private theorem five_or_six (L : Nat) (h : 5 ≤ L) : L = 5 ∨ 6 ≤ L := by
  omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

theorem actual196_0001000_eleven_four_sixth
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
    (hUthree : columnSum d L 3 = 11)
    (hUfour : columnSum d L 4 = 4) :
    5 ≤ columnSum d L 5 ∧ columnSum d L 5 ≤ 7 ∧
      Q (columnSum d L) L 3 = 16 ∧ Q (columnSum d L) L 4 = 18 := by
  have hres := OuterElevenActual196Residual.actual196_0001000_residual
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
  have hprefix : 4 ≤ L ∧ columnSum d L 0 = 1 ∧
      columnSum d L 1 = 7 ∧ columnSum d L 2 = 15 := by
    rcases hres with hzero | htwo | hnine
    · exact False.elim ((by decide : (0 : Nat) ≠ 2) (hzero.1.symm.trans hQone))
    · obtain ⟨_, hLfour, hUzero, hUone, hUtwo, _⟩ := htwo
      exact ⟨hLfour, hUzero, hUone, hUtwo⟩
    · exact False.elim ((by decide : (9 : Nat) ≠ 2) (hnine.symm.trans hQone))
  obtain ⟨hLfour, hUzero, hUone, hUtwo⟩ := hprefix
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hLfive := DecimalPrefixObstruction.prefix_width_ge_five
    (columnSum d L) L 1 7 15 hU ⟨hL, hUzero, hUone, hUtwo⟩
      (by decide) (by decide)
  have hLsix : 6 ≤ L := by
    rcases five_or_six L hLfive with hfive | hsix
    · have hsym := hU.2.2.2.1 0 hU.1
      have h04 : columnSum d L 0 = columnSum d L 4 := by
        simpa only [hfive, Nat.sub_zero] using hsym
      have h14 : (1 : Nat) = 4 := hUzero.symm.trans (h04.trans hUfour)
      exact False.elim ((by decide : ¬ ((1 : Nat) = 4)) h14)
    · exact hsix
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
  exact physical_six_boundary (columnSum d L) L hU hLsix
    hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree hUfour

#print axioms actual196_0001000_eleven_four_sixth

end P196.Actual196NongrowthAdjacency.OuterElevenFourSixth
