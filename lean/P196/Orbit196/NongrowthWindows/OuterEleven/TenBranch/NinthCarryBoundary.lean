import P196.Orbit196.NongrowthWindows.OuterEleven.Actual196Residual
import P196.Orbit196.NongrowthWindows.OuterEleven.TenBranch.FifthUpper
import P196.Orbit196.NongrowthWindows.OuterEleven.TenBranch.NinthSixth
import P196.Orbit196.NongrowthWindows.Predecessors.TenFifthSamePredecessors

/-! SOURCE_ONLY_UNCOMPILED.
This new consumer uses the accepted Upper and Ninth theorems on exactly
one actual196 0001000 history. Their original acceptance is separately
bound; no previously accepted proof is rerun here.
The SAME two canonical predecessors force U5 = 8 to U6 = 3, with
reflected carries (0,0,1), Q3 = Q4 = Q5 = 9 and Q6 >= 9.
The U5 = 9 tuples remain (7,17,17) and (9,9,9); U4 <= 8 is unresolved.
No whole-word witness or exclusion is asserted by the finite prefixes.
This source has not been compiled, decision-evaluated, replayed or audited.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenNinthCarryBoundary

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

private def seedSix (x : Nat) : Six := ⟨1, 7, 15, 10, 9, x⟩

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

private abbrev NinthBoundarySupport
    (x a b c d : Nat) (q : Six) : Prop :=
  (x = 8 ∧ (b = 1 ∨ (a = 0 ∧ c = 1)) ∧
    q.c3 = 9 ∧ q.c4 = 9 ∧
    q.c5 = 8 + 4 * a + 2 * b + c ∧
    (q.c5 = 9 → d = 1)) ∨
  (x = 9 ∧ a = 0 ∧ b = c ∧
    ((q.c3 = 7 ∧ q.c4 = 17 ∧ q.c5 = 17) ∨
     (q.c3 = 9 ∧ q.c4 = 9 ∧ q.c5 = 9)))

/-- A closed 2 * 2^6 boundary certificate, stated for ordinary kernel
decision checking. Its six boundary bits are supplied by actual carries
in the physical bridge. This source has not been compiled or evaluated. -/
private theorem finite_ninth_boundary_certificate :
    ∀ (x : Fin 2) (a b c d e f : Fin 2),
      let q := ngSix (ngSix (ngSix (seedSix (8 + x.val)) a.val) b.val) c.val
      SmallSix (ngSix (ngSix (gSix q d.val) e.val) f.val) →
      NinthBoundarySupport (8 + x.val) a.val b.val c.val d.val q := by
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
    (hUthree : U 3 = 10) (hUfour : U 4 = 9)
    (hUfive : U 5 = 8 ∨ U 5 = 9) :
    NinthBoundarySupport (U 5)
      (carry U (L - 6)) (carry (T U L) (L - 6))
      (carry (R U L) (L - 6)) (carry (Q U L) (L - 6))
      (readSix (Q U L)) := by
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
  let x : Fin 2 := ⟨U 5 - 8, by
    rcases hUfive with h8 | h9
    · rw [h8]
      decide
    · rw [h9]
      decide⟩
  have hxval : 8 + x.val = U 5 := by
    change 8 + (U 5 - 8) = U 5
    rcases hUfive with h8 | h9
    · rw [h8]
    · rw [h9]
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
  have hseed : readSix U = seedSix (8 + x.val) := by
    apply six_ext
    · exact hUzero
    · exact hUone
    · exact hUtwo
    · exact hUthree
    · exact hUfour
    · exact hxval.symm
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
  have hresult := finite_ninth_boundary_certificate x a b c d e f hDsmall
  rw [← hQread] at hresult
  simpa only [hxval] using hresult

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


private theorem incoming_eight_forces_nine
    (z v u a : Nat) (hz : z ≤ 18) (hv : v ≤ 1) (hl : 7 ≤ z)
    (hu : u = (z + 1) / 10) (ha : a = (z + v) / 10)
    (he : 8 + 10 * (u + 1) = z + 18 + a) :
    z = 9 ∧ u = 1 ∧ a = 1 ∧ v = 1 := by
  have hu_cases : u = 0 ∨ u = 1 := by omega
  have ha_cases : a = 0 ∨ a = 1 := by omega
  rcases hu_cases with rfl | rfl <;>
    rcases ha_cases with rfl | rfl <;> omega

private theorem incoming_nine_from_seven
    (z v u a : Nat) (hz : z ≤ 18) (hv : v ≤ 1)
    (hu : u = z / 10) (ha : a = (z + v) / 10)
    (he : 9 + 10 * u = z + 7 + a) :
    z = 2 ∨ z = 11 := by
  have hu_cases : u = 0 ∨ u = 1 := by omega
  have ha_cases : a = 0 ∨ a = 1 := by omega
  rcases hu_cases with rfl | rfl <;>
    rcases ha_cases with rfl | rfl <;> omega

private theorem delayed_two_or_eleven (z v : Nat)
    (hz : z = 2 ∨ z = 11) (hv : v ≤ 1) :
    (z + v) % 10 ≤ 3 := by
  rcases hz with rfl | rfl <;> omega

private theorem small_delayed_sum (z w v : Nat) (hv : v ≤ 3) :
    (z + w) % 10 + v ≤ 12 := by
  omega

private theorem high_one_lower (z v : Nat)
    (hv : v ≤ 1) (h : 1 = (z + v) / 10) : 9 ≤ z := by
  omega

private theorem nine_to_twelve_mod (z : Nat) (hl : 9 ≤ z) (hu : z ≤ 12) :
    (z + 1) % 10 ≤ 3 := by
  omega

private theorem small_reflected_zero (z v : Nat)
    (hz : z ≤ 8) (hv : v ≤ 1) : (z + v) / 10 = 0 := by
  omega

private theorem small_seventh_emission (z v : Nat)
    (hz : z ≤ 3) (hv : v ≤ 1) :
    (z + 0) % 10 + (z + v) % 10 ≤ 7 := by
  omega

private theorem seventeen_bit_div (v : Nat) (hv : v ≤ 1) :
    (17 + v) / 10 = 1 := by
  omega

private theorem seventeen_emission_carry (v w : Nat)
    (hv : v ≤ 1) (hw : w ≤ 1) :
    ((17 + v) % 10 + (17 + 0) % 10 + w) / 10 = 1 := by
  omega

private theorem seventh_three_forced
    (z a b c t r q : Nat)
    (hz : z ≤ 3) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (ht : t = (z + 0) % 10 + (z + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10)
    (hcarry : 1 = (r + c) / 10) (hlarge : 9 ≤ q) :
    z = 3 := by
  omega

private theorem zero_high_upper (z v : Nat)
    (h : 0 = (z + v) / 10) : z ≤ 9 := by
  omega

private theorem grown_width_eight (W L : Nat)
    (hW : 7 ≤ W) (hLW : L = W + 1) : 8 ≤ L := by
  omega

private theorem six_or_seven (L : Nat) (h : 6 ≤ L) : L = 6 ∨ 7 ≤ L := by
  omega

private theorem second_predecessor_index (t : Nat) (ht : 5 ≤ t) :
    t - 2 + 1 = t - 1 := by
  omega

private theorem fifth_coordinate_of_five (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4] = [a, b, c, d, e]) : q 4 = e := by
  exact (List.cons.inj (List.cons.inj (List.cons.inj
    (List.cons.inj (List.cons.inj h).2).2).2).2).1

private theorem second_coordinate_of_five (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4] = [a, b, c, d, e]) : q 1 = b := by
  exact (List.cons.inj (List.cons.inj h).2).1

/-- The same age inference already used in accepted TenFifth history. -/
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

/-- The SAME growing grandpredecessor rules out a zero predecessor fifth coefficient. -/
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

private theorem incoming_eight_seventh_data
    (P : Nat → Nat) (W : Nat) (hP : Admissible W P) (hW : 7 ≤ W)
    (hg : carry P W = 1) (hPfour : P 4 = 17)
    (hPlow5 : carry P 5 = 1) (hPhigh4 : carry P (W - 4) = 1)
    (hCurrentFive : nextColumns P W 5 = 8) (hPfiveLower : 7 ≤ P 5) :
    P 5 = 9 ∧ carry P 6 = 1 ∧ carry P (W - 6) = 1 ∧
      nextColumns P W 6 = (P 6 + 1) % 10 := by
  have hi5 : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW
  have hi6 : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hW
  have hindex4 : W - 5 + 1 = W - 4 := by omega
  have hindex5 : W - 1 - 5 = W - 6 := Nat.sub_sub W 1 5
  have hEq := next_column_overflow_interior P W 5
    (by decide) hi5 hP.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hindex4,
    hCurrentFive, hPfour, hPlow5, hPhigh4] at hEq
  have hEq' :
      8 + 10 * (carry P 6 + 1) =
        P 5 + 18 + carry P (W - 5) := by
    simpa only [Nat.add_assoc (P 5) 17 1] using hEq
  have hLow6 : carry P 6 = (P 5 + 1) / 10 := by
    change (P 5 + carry P 5) / 10 = (P 5 + 1) / 10
    rw [hPlow5]
  have hHigh5 := (folded_carry_transition P W 5 hi5 hP.2.2.2.1).2
  rw [hindex5] at hHigh5
  have hBound5 := hP.2.2.1 5 hi5
  have hHigh6Bound :=
    carry_bounded P W hP.2.2.1 (W - 6) (Nat.sub_le W 6)
  obtain ⟨hPfive, hPlow6, _hPhigh5, hPhigh6⟩ :=
    incoming_eight_forces_nine (P 5) (carry P (W - 6))
      (carry P 6) (carry P (W - 5))
      hBound5 hHigh6Bound hPfiveLower hLow6 hHigh5 hEq'
  have hDelay := folded_delay_update P W 5 hi5 hP.2.2.2.1
  rw [hindex5, hPfive, hPhigh6] at hDelay
  have hDelayZero : extended P W (W - 6) = 0 := hDelay
  have hEmit := folded_emission_overflow P W 6 hi6 hg
  rw [hPlow6, hDelayZero] at hEmit
  have hSix : nextColumns P W 6 = (P 6 + 1) % 10 := by
    simpa only [Nat.add_zero] using hEmit
  exact ⟨hPfive, hPlow6, hPhigh6, hSix⟩


/-- The SAME grandpredecessor limits the predecessor's next coefficient. -/
private theorem grand_incoming_nine_seventh_bound
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hg : carry A V = 1) (hAfour : A 4 = 7)
    (hAlow5 : carry A 5 = 0) (hAhigh4 : carry A (V - 4) = 0)
    (hCurrentFive : nextColumns A V 5 = 9) :
    nextColumns A V 6 ≤ 12 := by
  have hi5 : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hV
  have hi6 : 6 < V := Nat.lt_of_lt_of_le (by decide : 6 < 7) hV
  have hindex4 : V - 5 + 1 = V - 4 := by omega
  have hindex5 : V - 1 - 5 = V - 6 := Nat.sub_sub V 1 5
  have hEq := next_column_overflow_interior A V 5
    (by decide) hi5 hA.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hindex4,
    hCurrentFive, hAfour, hAlow5, hAhigh4] at hEq
  have hEq' : 9 + 10 * carry A 6 = A 5 + 7 + carry A (V - 5) := by
    simpa only [Nat.add_zero] using hEq
  have hLow6 : carry A 6 = A 5 / 10 := by
    change (A 5 + carry A 5) / 10 = A 5 / 10
    rw [hAlow5, Nat.add_zero]
  have hHigh5 := (folded_carry_transition A V 5 hi5 hA.2.2.2.1).2
  rw [hindex5] at hHigh5
  have hHigh6Bound :=
    carry_bounded A V hA.2.2.1 (V - 6) (Nat.sub_le V 6)
  have hAfive := incoming_nine_from_seven (A 5) (carry A (V - 6))
    (carry A 6) (carry A (V - 5))
    (hA.2.2.1 5 hi5) hHigh6Bound hLow6 hHigh5 hEq'
  have hDelay := folded_delay_update A V 5 hi5 hA.2.2.2.1
  have hDelay' : extended A V (V - 6) = (A 5 + carry A (V - 6)) % 10 := by
    simpa only [hindex5] using hDelay
  have hDelayBound : extended A V (V - 6) ≤ 3 := by
    rw [hDelay']
    exact delayed_two_or_eleven _ _ hAfive hHigh6Bound
  have hEmit := folded_emission_overflow A V 6 hi6 hg
  rw [hEmit]
  exact small_delayed_sum (A 6) (carry A 6) (extended A V (V - 6)) hDelayBound

private theorem ten_ninth_low_six
    (U : Nat → Nat)
    (hUzero : U 0 = 1) (hUone : U 1 = 7) (hUtwo : U 2 = 15)
    (hUthree : U 3 = 10) (hUfour : U 4 = 9) (hUfive : U 5 = 8) :
    carry U 5 = 1 ∧ carry U 6 = 0 := by
  have h1 : carry U 1 = 0 := by
    change (U 0 + 0) / 10 = 0
    rw [hUzero]
  have h2 : carry U 2 = 0 := by
    change (U 1 + carry U 1) / 10 = 0
    rw [hUone, h1]
  have h3 : carry U 3 = 1 := by
    change (U 2 + carry U 2) / 10 = 1
    rw [hUtwo, h2]
  have h4 : carry U 4 = 1 := by
    change (U 3 + carry U 3) / 10 = 1
    rw [hUthree, h3]
  have h5 : carry U 5 = 1 := by
    change (U 4 + carry U 4) / 10 = 1
    rw [hUfour, h4]
  have h6 : carry U 6 = 0 := by
    change (U 5 + carry U 5) / 10 = 0
    rw [hUfive, h5]
  exact ⟨h5, h6⟩


/-- A small actual seventh coefficient fixes the first two reflected
boundary carries; no abstract transition is assumed. -/
private theorem small_seventh_initial_highs
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 7 ≤ L)
    (hcU : carry U L = 0)
    (hUzero : U 0 = 1) (hUone : U 1 = 7) (hUtwo : U 2 = 15)
    (hUthree : U 3 = 10) (hUfour : U 4 = 9) (hUfive : U 5 = 8)
    (hUsix : U 6 ≤ 3) :
    carry U (L - 6) = 0 ∧ carry (T U L) (L - 6) = 0 := by
  have hi6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  have hindex6 : L - 1 - 6 = L - 7 := Nat.sub_sub L 1 6
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  obtain ⟨_hUlow5, hUlow6⟩ :=
    ten_ninth_low_six U hUzero hUone hUtwo hUthree hUfour hUfive
  have hUhigh7Bound :=
    carry_bounded U L hU.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hUtrans6 := (folded_carry_transition U L 6 hi6 hU.2.2.2.1).2
  rw [hindex6] at hUtrans6
  have hAzero : carry U (L - 6) = 0 :=
    hUtrans6.trans (small_reflected_zero _ _
      (Nat.le_trans hUsix (by decide : 3 ≤ 8)) hUhigh7Bound)
  have hTemit6 := folded_emission_no_overflow U L 6 hi6 hU.2.2.2.1 hcU
  rw [hindex6, hUlow6] at hTemit6
  have hTsix : T U L 6 ≤ 7 := by
    change nextColumns U L 6 ≤ 7
    rw [hTemit6]
    exact small_seventh_emission _ _ hUsix hUhigh7Bound
  have hThigh7Bound :=
    carry_bounded (T U L) L hT.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hTtrans6 := (folded_carry_transition (T U L) L 6 hi6 hT.2.2.2.1).2
  rw [hindex6] at hTtrans6
  have hBzero : carry (T U L) (L - 6) = 0 :=
    hTtrans6.trans (small_reflected_zero _ _
      (Nat.le_trans hTsix (by decide : 7 ≤ 8)) hThigh7Bound)
  exact ⟨hAzero, hBzero⟩

/-- The future carry supplied by the original small terminal word joins
the SAME actual seventh column and forces its value to three. -/
private theorem small_seventh_forces_three
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 7 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hUzero : U 0 = 1) (hUone : U 1 = 7) (hUtwo : U 2 = 15)
    (hUthree : U 3 = 10) (hUfour : U 4 = 9) (hUfive : U 5 = 8)
    (hUsix : U 6 ≤ 3)
    (hAzero : carry U (L - 6) = 0)
    (hBzero : carry (T U L) (L - 6) = 0)
    (hCone : carry (R U L) (L - 6) = 1)
    (hDone : carry (Q U L) (L - 6) = 1) :
    U 6 = 3 ∧ 9 ≤ Q U L 6 := by
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 7) hL
  have hi6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  have hindex5 : L - 1 - 5 = L - 6 := Nat.sub_sub L 1 5
  have hindex6 : L - 1 - 6 = L - 7 := Nat.sub_sub L 1 6
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hQad : Admissible L (Q U L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hR
  obtain ⟨hUlow5, hUlow6⟩ :=
    ten_ninth_low_six U hUzero hUone hUtwo hUthree hUfour hUfive
  have hTemit5 := folded_emission_no_overflow U L 5 hi5 hU.2.2.2.1 hcU
  rw [hindex5, hUfive, hUlow5, hAzero] at hTemit5
  have hTfive : T U L 5 = 17 := hTemit5
  have hTlow5Bound :=
    carry_bounded (T U L) L hT.2.2.1 5 (Nat.le_of_lt hi5)
  have hTlow6 : carry (T U L) 6 = 1 := by
    change (T U L 5 + carry (T U L) 5) / 10 = 1
    rw [hTfive]
    exact seventeen_bit_div _ hTlow5Bound
  have hRemit5 :=
    folded_emission_no_overflow (T U L) L 5 hi5 hT.2.2.2.1 hcT
  change R U L 5 = _ at hRemit5
  rw [hindex5, hTfive, hBzero] at hRemit5
  have hRlow5Bound :=
    carry_bounded (R U L) L hR.2.2.1 5 (Nat.le_of_lt hi5)
  have hRlow6 : carry (R U L) 6 = 1 := by
    change (R U L 5 + carry (R U L) 5) / 10 = 1
    rw [hRemit5]
    exact seventeen_emission_carry _ _ hTlow5Bound hRlow5Bound
  have hUhigh7Bound :=
    carry_bounded U L hU.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hThigh7Bound :=
    carry_bounded (T U L) L hT.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hRhigh7Bound :=
    carry_bounded (R U L) L hR.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hQhigh7Bound :=
    carry_bounded (Q U L) L hQad.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hTemit6 := folded_emission_no_overflow U L 6 hi6 hU.2.2.2.1 hcU
  change T U L 6 = _ at hTemit6
  rw [hindex6, hUlow6] at hTemit6
  have hRemit6 :=
    folded_emission_no_overflow (T U L) L 6 hi6 hT.2.2.2.1 hcT
  change R U L 6 = _ at hRemit6
  rw [hindex6, hTlow6] at hRemit6
  have hQemit6 :=
    folded_emission_no_overflow (R U L) L 6 hi6 hR.2.2.2.1 hcR
  change Q U L 6 = _ at hQemit6
  rw [hindex6, hRlow6] at hQemit6
  have hRtrans6 := (folded_carry_transition (R U L) L 6 hi6 hR.2.2.2.1).2
  rw [hindex6, hCone] at hRtrans6
  have hQtrans6 := (folded_carry_transition (Q U L) L 6 hi6 hQad.2.2.2.1).2
  rw [hindex6, hDone] at hQtrans6
  have hQlarge : 9 ≤ Q U L 6 := high_one_lower _ _ hQhigh7Bound hQtrans6
  have hThree : U 6 = 3 := seventh_three_forced
    (U 6) (carry U (L - 7)) (carry (T U L) (L - 7))
    (carry (R U L) (L - 7)) (T U L 6) (R U L 6) (Q U L 6)
    hUsix hUhigh7Bound hThigh7Bound hRhigh7Bound
    hTemit6 hRemit6 hQemit6 hRtrans6 hQlarge
  exact ⟨hThree, hQlarge⟩

private theorem five_or_six (L : Nat) (h : 5 ≤ L) : L = 5 ∨ 6 ≤ L := by
  omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem ninth_boundary_of_upper (x : Nat)
    (hUpper : x ≤ 9) (hNot : ¬ x ≤ 8) : x = 9 := by
  omega

theorem actual196_0001000_ten_ninth_carry_boundary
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
    columnSum d L 4 ≤ 8 ∨
      (columnSum d L 4 = 9 ∧ 8 ≤ L ∧ columnSum d L 6 ≤ 9 ∧
        ((columnSum d L 5 = 8 ∧ columnSum d L 6 = 3 ∧
          carry (columnSum d L) (L - 6) = 0 ∧
          carry (T (columnSum d L) L) (L - 6) = 0 ∧
          carry (R (columnSum d L) L) (L - 6) = 1 ∧
          carry (Q (columnSum d L) L) (L - 6) = 1 ∧
          Q (columnSum d L) L 3 = 9 ∧ Q (columnSum d L) L 4 = 9 ∧
          Q (columnSum d L) L 5 = 9 ∧ 9 ≤ Q (columnSum d L) L 6) ∨
         (columnSum d L 5 = 9 ∧
          carry (columnSum d L) (L - 6) = 0 ∧
          carry (T (columnSum d L) L) (L - 6) =
            carry (R (columnSum d L) L) (L - 6) ∧
          ((Q (columnSum d L) L 3 = 7 ∧
            Q (columnSum d L) L 4 = 17 ∧ Q (columnSum d L) L 5 = 17) ∨
           (Q (columnSum d L) L 3 = 9 ∧
            Q (columnSum d L) L 4 = 9 ∧ Q (columnSum d L) L 5 = 9))))) := by
  have hUpper :=
    OuterElevenTenFifthUpper.actual196_0001000_ten_fifth_upper
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  by_cases hAtMostEight : columnSum d L 4 ≤ 8
  · exact Or.inl hAtMostEight
  have hUfour : columnSum d L 4 = 9 :=
    ninth_boundary_of_upper (columnSum d L 4) hUpper hAtMostEight
  have hUfive :=
    OuterElevenTenNinthSixth.actual196_0001000_ten_ninth_sixth
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hUfour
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
      have h19 : (1 : Nat) = 9 := hUzero.symm.trans (h04.trans hUfour)
      exact False.elim ((by decide : ¬ ((1 : Nat) = 9)) h19)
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
  have hBoundary := physical_six_boundary (columnSum d L) L hU hLsix
    hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree hUfour hUfive
  obtain ⟨p, W, hp⟩ := canonical_exists
    (orbit 196 (t - 1)) (orbit_positive 196 (by decide) (t - 1))
  obtain ⟨a, V, ha⟩ := canonical_exists
    (orbit 196 (t - 2)) (orbit_positive 196 (by decide) (t - 2))
  have hhistory := P196.Direct196Nongrowth.TenFifthSamePredecessors.actual196_history
    t a p d V W L 9 ha hp hcan hLsix (by decide) (by decide)
    (by simp only [hUzero, hUone, hUtwo, hUthree, hUfour])
  obtain ⟨hVsix, hWseven, _hWV, hLW, hpredPrefix, hgrandPrefix,
    hgrandGrow, hpredGrow,
    _hGrandLow1, _hGrandLow2, _hGrandLow3, _hGrandLow4, hGrandLow5,
    _hGrandHigh1, _hGrandHigh2, _hGrandHigh3, hGrandHigh4,
    _hPredLow1, _hPredLow2, _hPredLow3, _hPredLow4, hPredLow5,
    _hPredHigh1, _hPredHigh2, _hPredHigh3, hPredHigh4⟩ := hhistory
  have hLeight : 8 ≤ L := grown_width_eight W L hWseven hLW
  have hLseven : 7 ≤ L := Nat.le_trans (by decide : 7 ≤ 8) hLeight
  have hPredFour : columnSum p W 4 = 17 :=
    fifth_coordinate_of_five (columnSum p W) 10 6 9 1 17 hpredPrefix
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
  have hi5pred : 5 < W + 1 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 5 < 7) hWseven) (Nat.lt_succ_self W)
  have hi6pred : 6 < W + 1 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 6 < 7) hWseven) (Nat.lt_succ_self W)
  have hActualFive : nextColumns (columnSum p W) W 5 = columnSum d L 5 := by
    rw [hnextRow]
    exact hNextColumns 5 hi5pred
  have hActualSix : nextColumns (columnSum p W) W 6 = columnSum d L 6 := by
    rw [hnextRow]
    exact hNextColumns 6 hi6pred
  rcases hBoundary with hEight | hNine
  · obtain ⟨hFiveEight, hBoundaryCarry, hQthree, hQfour,
      hQfiveFormula, hNineQhigh⟩ := hEight
    have hPredAd : Admissible W (columnSum p W) :=
      NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
    have hGrandAd : Admissible V (columnSum a V) :=
      NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
    have hGrandOne : columnSum a V 1 = 16 :=
      second_coordinate_of_five (columnSum a V) 9 16 11 9 7 hgrandPrefix
    have hGrandFour : columnSum a V 4 = 7 :=
      fifth_coordinate_of_five (columnSum a V) 9 16 11 9 7 hgrandPrefix
    have hVseven : 7 ≤ V :=
      grand_width_seven (columnSum a V) V hGrandAd hVsix hGrandOne hGrandFour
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
    have hi5grand : 5 < V + 1 :=
      Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 5 < 7) hVseven) (Nat.lt_succ_self V)
    have hi6grand : 6 < V + 1 :=
      Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 6 < 7) hVseven) (Nat.lt_succ_self V)
    have hGrandActualFive : nextColumns (columnSum a V) V 5 = columnSum p W 5 := by
      rw [hnextRowGrand]
      exact hNextColumnsGrand 5 hi5grand
    have hGrandActualSix : nextColumns (columnSum a V) V 6 = columnSum p W 6 := by
      rw [hnextRowGrand]
      exact hNextColumnsGrand 6 hi6grand
    have hPredFiveLower : 7 ≤ columnSum p W 5 := by
      rw [← hGrandActualFive]
      exact grand_incoming_fifth_lower (columnSum a V) V hGrandAd hVseven
        hgrandGrow hGrandFour hGrandLow5
    obtain ⟨hPfive, _hPlow6, hPhigh6, hPemit6⟩ :=
      incoming_eight_seventh_data (columnSum p W) W hPredAd hWseven
        hpredGrow hPredFour hPredLow5 hPredHigh4
        (hActualFive.trans hFiveEight) hPredFiveLower
    have hPredSixUpper : columnSum p W 6 ≤ 12 := by
      rw [← hGrandActualSix]
      exact grand_incoming_nine_seventh_bound (columnSum a V) V hGrandAd hVseven
        hgrandGrow hGrandFour hGrandLow5 hGrandHigh4
        (hGrandActualFive.trans hPfive)
    have hi6predOld : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hWseven
    have hPredHigh7Bound :=
      carry_bounded (columnSum p W) W hPredAd.2.2.1 (W - 7) (Nat.sub_le W 7)
    have hPredTrans6 :=
      (folded_carry_transition (columnSum p W) W 6 hi6predOld hPredAd.2.2.2.1).2
    rw [show W - 1 - 6 = W - 7 from Nat.sub_sub W 1 6, hPhigh6] at hPredTrans6
    have hPredSixLower : 9 ≤ columnSum p W 6 :=
      high_one_lower _ _ hPredHigh7Bound hPredTrans6
    have hUsixSmall : columnSum d L 6 ≤ 3 := by
      rw [← hActualSix, hPemit6]
      exact nine_to_twelve_mod _ hPredSixLower hPredSixUpper
    obtain ⟨hAzero, hBzero⟩ :=
      small_seventh_initial_highs (columnSum d L) L hU hLseven hcU
        hUzero hUone hUtwo hUthree hUfour hFiveEight hUsixSmall
    have hCone : carry (R (columnSum d L) L) (L - 6) = 1 := by
      rcases hBoundaryCarry with hBone | hAC
      · exact False.elim ((by decide : (0 : Nat) ≠ 1) (hBzero.symm.trans hBone))
      · exact hAC.2
    have hQfiveNine : Q (columnSum d L) L 5 = 9 := by
      simpa only [hAzero, hBzero, hCone] using hQfiveFormula
    have hDone : carry (Q (columnSum d L) L) (L - 6) = 1 :=
      hNineQhigh hQfiveNine
    obtain ⟨hUsixThree, hQlarge⟩ :=
      small_seventh_forces_three (columnSum d L) L hU hLseven hcU hcT hcR
        hUzero hUone hUtwo hUthree hUfour hFiveEight hUsixSmall
        hAzero hBzero hCone hDone
    have hUsix : columnSum d L 6 ≤ 9 := by
      rw [hUsixThree]
      decide
    exact Or.inr ⟨hUfour, hLeight, hUsix,
      Or.inl ⟨hFiveEight, hUsixThree, hAzero, hBzero, hCone, hDone,
        hQthree, hQfour, hQfiveNine, hQlarge⟩⟩
  · obtain ⟨hFiveNine, hAzero, hBC, hTuples⟩ := hNine
    have hi6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 8) hLeight
    have hUtrans6 :=
      (folded_carry_transition (columnSum d L) L 6 hi6 hU.2.2.2.1).2
    rw [show L - 1 - 6 = L - 7 from Nat.sub_sub L 1 6, hAzero] at hUtrans6
    have hUsix : columnSum d L 6 ≤ 9 :=
      zero_high_upper _ _ hUtrans6
    exact Or.inr ⟨hUfour, hLeight, hUsix,
      Or.inr ⟨hFiveNine, hAzero, hBC, hTuples⟩⟩

#print axioms actual196_0001000_ten_ninth_carry_boundary

end P196.Actual196NongrowthAdjacency.OuterElevenTenNinthCarryBoundary
