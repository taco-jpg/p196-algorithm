import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory DecimalZeroGap

namespace P196.Direct196Nongrowth.ResidualThirdColumnSeven

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]


private theorem growing_emission_five (q : Nat → Nat) (L : Nat)
    (hL : 6 < L) (hg : carry q L = 1) :
    nextColumns q L 5 = output q 5 + backOutput q L 4 := by
  have he := folded_emission_overflow q L 5 (by omega) hg
  have hi : L - 5 < L := by omega
  simp only [extended, if_pos hi] at he
  change nextColumns q L 5 = output q 5 + output q (L - 5) at he
  have hind : L - 5 = L - 1 - 4 := by omega
  simpa only [hind, backOutput] using he


private theorem growing_emission_six (q : Nat → Nat) (L : Nat)
    (hL : 6 < L) (hg : carry q L = 1) :
    nextColumns q L 6 = output q 6 + backOutput q L 5 := by
  have he := folded_emission_overflow q L 6 hL hg
  have hi : L - 6 < L := by omega
  simp only [extended, if_pos hi] at he
  change nextColumns q L 6 = output q 6 + output q (L - 6) at he
  have hind : L - 6 = L - 1 - 5 := by omega
  simpa only [hind, backOutput] using he


private theorem growing_emission_seven (q : Nat → Nat) (L : Nat)
    (hL : 7 < L) (hg : carry q L = 1) :
    nextColumns q L 7 = output q 7 + backOutput q L 6 := by
  have he := folded_emission_overflow q L 7 hL hg
  have hi : L - 7 < L := by omega
  simp only [extended, if_pos hi] at he
  change nextColumns q L 7 = output q 7 + output q (L - 7) at he
  have hind : L - 7 = L - 1 - 6 := by omega
  simpa only [hind, backOutput] using he

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem ng_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i+1) := by
  have ef := column_equation q i
  have eb := back_column_equation q L i ha.2.2.2.1 hi
  have ee := ng_emission q L i hng
  omega

private theorem fourteen_eight_cut (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 < L) (hng : carry q L = 0)
    (hq : q 5 = 14) (hlow : carry q 5 = 0)
    (hnext : nextColumns q L 5 = 8) :
    carry q 6 = 1 ∧ backCarry q L 6 = 0 := by
  have ef := column_equation q 5
  change output q 5 + 10 * carry q 6 = q 5 + carry q 5 at ef
  have eb := back_column_equation q L 5 ha.2.2.2.1 (by omega)
  change backOutput q L 5 + 10 * backCarry q L 5 =
    q 5 + backCarry q L 6 at eb
  have ee := ng_emission q L 5 hng
  have ho := output_bounded q 5
  have hb := backCarry_bounded q L 6 ha.2.2.1
  simp only [hq, hlow, hnext] at ef eb ee
  omega

private theorem eight_seventeen_cut (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 < L) (hng : carry q L = 0)
    (hq : q 5 = 8) (hlow : carry q 5 = 1)
    (hnext : nextColumns q L 5 = 17) :
    carry q 6 = 0 ∧ backCarry q L 6 = 0 := by
  have ef := column_equation q 5
  change output q 5 + 10 * carry q 6 = q 5 + carry q 5 at ef
  have eb := back_column_equation q L 5 ha.2.2.2.1 (by omega)
  change backOutput q L 5 + 10 * backCarry q L 5 =
    q 5 + backCarry q L 6 at eb
  have ee := ng_emission q L 5 hng
  have ho := output_bounded q 5
  have hb := backCarry_bounded q L 6 ha.2.2.1
  simp only [hq, hlow, hnext] at ef eb ee
  omega

private theorem seventeen_fifteen_cut (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 < L) (hng : carry q L = 0)
    (hq : q 5 = 17) (hlow : carry q 5 = 0)
    (hnext : nextColumns q L 5 = 15) :
    carry q 6 = 1 ∧ backCarry q L 6 = 1 := by
  have ef := column_equation q 5
  change output q 5 + 10 * carry q 6 = q 5 + carry q 5 at ef
  have eb := back_column_equation q L 5 ha.2.2.2.1 (by omega)
  change backOutput q L 5 + 10 * backCarry q L 5 =
    q 5 + backCarry q L 6 at eb
  have ee := ng_emission q L 5 hng
  have ho := output_bounded q 5
  have hb := backCarry_bounded q L 6 ha.2.2.1
  simp only [hq, hlow, hnext] at ef eb ee
  omega

private theorem growing_four_nine_cut (x : Nat → Nat) (P : Nat)
    (hx : Admissible P x) (hP : 6 < P) (hg : carry x P = 1)
    (h4 : x 4 = 4) (h5 : x 5 = 9)
    (hnext : nextColumns x P 5 = 14) :
    carry x 6 = 0 ∧ backCarry x P 5 = 1 ∧
    backCarry x P 6 = 1 ∧ backOutput x P 5 = 0 := by
  have ef4 := column_equation x 4
  change output x 4 + 10 * carry x 5 = x 4 + carry x 4 at ef4
  have ef5 := column_equation x 5
  change output x 5 + 10 * carry x 6 = x 5 + carry x 5 at ef5
  have eb4 := back_column_equation x P 4 hx.2.2.2.1 (by omega)
  change backOutput x P 4 + 10 * backCarry x P 4 =
    x 4 + backCarry x P 5 at eb4
  have eb5 := back_column_equation x P 5 hx.2.2.2.1 (by omega)
  change backOutput x P 5 + 10 * backCarry x P 5 =
    x 5 + backCarry x P 6 at eb5
  have ee := growing_emission_five x P hP hg
  have hl4 := carry_bounded x P hx.2.2.1 4 (by omega)
  have hb5 := backCarry_bounded x P 5 hx.2.2.1
  have hb6 := backCarry_bounded x P 6 hx.2.2.1
  have ho4 := output_bounded x 4
  have ho5 := output_bounded x 5
  have hbo5 := output_bounded x (P-1-5)
  change backOutput x P 5 ≤ 9 at hbo5
  simp only [h4, h5, hnext] at ef4 ef5 eb4 eb5 ee
  omega

private theorem zero_cuts_make_small (w v s : Nat → Nat) (L : Nat)
    (hw : Admissible L w) (hv : Admissible L v) (hs : Admissible L s)
    (hL : 7 < L) (hwng : carry w L = 0) (hvng : carry v L = 0)
    (hwv : nextColumns w L 7 = v 7) (hvs : nextColumns v L 7 = s 7)
    (hwl : carry w 7 = 0) (hwb : backCarry w L 7 = 0)
    (hvl : carry v 7 = 0) (hvb : backCarry v L 7 = 0)
    (hsb : backCarry s L 7 = 0) : w 7 ≤ 2 := by
  have ew := ng_relation w L 7 hw hL hwng
  change nextColumns w L 7 + 10 * (carry w 8 + backCarry w L 7) =
    2 * w 7 + carry w 7 + backCarry w L 8 at ew
  have ev := ng_relation v L 7 hv hL hvng
  change nextColumns v L 7 + 10 * (carry v 8 + backCarry v L 7) =
    2 * v 7 + carry v 7 + backCarry v L 8 at ev
  have lw := low_bounds w 7
  change 10 * carry w 8 ≤ w 7 + carry w 7 ∧
    w 7 + carry w 7 ≤ 10 * carry w 8 + 9 at lw
  have lv := low_bounds v 7
  change 10 * carry v 8 ≤ v 7 + carry v 7 ∧
    v 7 + carry v 7 ≤ 10 * carry v 8 + 9 at lv
  have bw := back_bounds w L 7 hw hL
  change 10 * backCarry w L 7 ≤ w 7 + backCarry w L 8 ∧
    w 7 + backCarry w L 8 ≤ 10 * backCarry w L 7 + 9 at bw
  have bv := back_bounds v L 7 hv hL
  change 10 * backCarry v L 7 ≤ v 7 + backCarry v L 8 ∧
    v 7 + backCarry v L 8 ≤ 10 * backCarry v L 7 + 9 at bv
  have bs := back_bounds s L 7 hs hL
  change 10 * backCarry s L 7 ≤ s 7 + backCarry s L 8 ∧
    s 7 + backCarry s L 8 ≤ 10 * backCarry s L 7 + 9 at bs
  simp only [hwv, hvs, hwl, hwb, hvl, hvb, hsb] at ew ev lw lv bw bv bs
  omega

theorem residual_third_column_seven
    (x w v s m : Nat → Nat) (P Q : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hroom : 7 < P) (hwidth : Q = P + 1)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ i, i < P → nextColumns x P i = w i)
    (hwv : ∀ i, i < Q → nextColumns w Q i = v i)
    (hvs : ∀ i, i < Q → nextColumns v Q i = s i)
    (hsm : ∀ i, i < Q → nextColumns s Q i = m i)
    (hwp : [w 0,w 1,w 2,w 3,w 4,w 5] = [1,6,8,5,6,14])
    (hvp : [v 0,v 1,v 2,v 3,v 4,v 5] = [2,12,16,10,13,8])
    (hsp : [s 0,s 1,s 2,s 3,s 4,s 5] = [5,5,14,2,7,17])
    (hm5 : m 5 = 15) (hxlast : x 4 = 4 ∧ x 5 = 9) :
    (x 6 = 9 ∨ x 6 = 11 ∨ x 6 = 12 ∨ x 6 = 13 ∨ x 6 = 14) ∧
    (w 6 = 1 ∨ w 6 = 2 ∨ w 6 = 3 ∨ w 6 = 4 ∨ w 6 = 9) ∧
    m 6 ≠ 9 ∧
    (m 6 = 0 →
      x 6 = 11 ∧ w 6 = 1 ∧ v 6 = 4 ∧ s 6 = 9 ∧
      w 7 = 9 ∧ v 7 = 9 ∧ s 7 = 9 ∧ m 7 = 0 ∧
      x 7 = 7 + 9 * backCarry x P 7 ∧
      carry x 8 = backCarry x P 7 ∧
      carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
      backCarry w Q 8 = 1 ∧ backCarry v Q 8 = 1 ∧ backCarry s Q 8 = 1) ∧
    (x 6 = 14 →
      m 6 = 18 ∧ x 7 = 9 ∧ w 7 = 4 ∧
      backCarry x P 7 = 0 ∧ backCarry x P 8 = 0 ∧
      carry x 8 = 1 ∧ carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
      v 7 = 8 + backCarry w Q 8 ∧
      s 7 = 16 + 2 * backCarry w Q 8 + backCarry v Q 8 ∧
      m 7 = 13 + 4 * backCarry w Q 8 + 2 * backCarry v Q 8 + backCarry s Q 8 ∧
      backCarry w Q 8 + backCarry v Q 8 ≤ 1 ∧ 13 ≤ m 7 ∧ m 7 ≤ 18) := by
  have hQ : 7 < Q := by omega
  have hw0 := (List.cons.inj hwp).1
  have hw1 := (List.cons.inj ((List.cons.inj hwp).2)).1
  have hw2 := (List.cons.inj ((List.cons.inj ((List.cons.inj hwp).2)).2)).1
  have hw3 := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj hwp).2)).2)).2)).1
  have hw4 := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj hwp).2)).2)).2)).2)).1
  have hw5 := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj hwp).2)).2)).2)).2)).2)).1
  have hv0 := (List.cons.inj hvp).1
  have hv1 := (List.cons.inj ((List.cons.inj hvp).2)).1
  have hv2 := (List.cons.inj ((List.cons.inj ((List.cons.inj hvp).2)).2)).1
  have hv3 := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj hvp).2)).2)).2)).1
  have hv4 := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj hvp).2)).2)).2)).2)).1
  have hv5 := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj hvp).2)).2)).2)).2)).2)).1
  have hs0 := (List.cons.inj hsp).1
  have hs1 := (List.cons.inj ((List.cons.inj hsp).2)).1
  have hs2 := (List.cons.inj ((List.cons.inj ((List.cons.inj hsp).2)).2)).1
  have hs3 := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj hsp).2)).2)).2)).1
  have hs4 := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj hsp).2)).2)).2)).2)).1
  have hs5 := (List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj ((List.cons.inj hsp).2)).2)).2)).2)).2)).1
  have hwl5 : carry w 5 = 0 := by simp [carry, hw0, hw1, hw2, hw3, hw4]
  have hvl5 : carry v 5 = 1 := by simp [carry, hv0, hv1, hv2, hv3, hv4]
  have hsl5 : carry s 5 = 0 := by simp [carry, hs0, hs1, hs2, hs3, hs4]
  have hW := fourteen_eight_cut w Q hw (by omega) hwng hw5 hwl5
    ((hwv 5 (by omega)).trans hv5)
  have hV := eight_seventeen_cut v Q hv (by omega) hvng hv5 hvl5
    ((hvs 5 (by omega)).trans hs5)
  have hS := seventeen_fifteen_cut s Q hs (by omega) hsng hs5 hsl5
    ((hsm 5 (by omega)).trans hm5)
  have hX := growing_four_nine_cut x P hx (by omega) hxg hxlast.1 hxlast.2
    ((hxw 5 (by omega)).trans hw5)
  have lx6 := low_bounds x 6
  change 10 * carry x 7 ≤ x 6 + carry x 6 ∧
    x 6 + carry x 6 ≤ 10 * carry x 7 + 9 at lx6
  have bx6 := back_bounds x P 6 hx (by omega)
  change 10 * backCarry x P 6 ≤ x 6 + backCarry x P 7 ∧
    x 6 + backCarry x P 7 ≤ 10 * backCarry x P 6 + 9 at bx6
  have qx6 := hx.2.2.1 6 (by omega)
  have cx7 := carry_bounded x P hx.2.2.1 7 (by omega)
  have dx7 := backCarry_bounded x P 7 hx.2.2.1
  have lx7 := low_bounds x 7
  change 10 * carry x 8 ≤ x 7 + carry x 7 ∧
    x 7 + carry x 7 ≤ 10 * carry x 8 + 9 at lx7
  have bx7 := back_bounds x P 7 hx (by omega)
  change 10 * backCarry x P 7 ≤ x 7 + backCarry x P 8 ∧
    x 7 + backCarry x P 8 ≤ 10 * backCarry x P 7 + 9 at bx7
  have qx7 := hx.2.2.1 7 (by omega)
  have cx8 := carry_bounded x P hx.2.2.1 8 (by omega)
  have dx8 := backCarry_bounded x P 8 hx.2.2.1
  have lw6 := low_bounds w 6
  change 10 * carry w 7 ≤ w 6 + carry w 6 ∧
    w 6 + carry w 6 ≤ 10 * carry w 7 + 9 at lw6
  have bw6 := back_bounds w Q 6 hw (by omega)
  change 10 * backCarry w Q 6 ≤ w 6 + backCarry w Q 7 ∧
    w 6 + backCarry w Q 7 ≤ 10 * backCarry w Q 6 + 9 at bw6
  have qw6 := hw.2.2.1 6 (by omega)
  have cw7 := carry_bounded w Q hw.2.2.1 7 (by omega)
  have dw7 := backCarry_bounded w Q 7 hw.2.2.1
  have lw7 := low_bounds w 7
  change 10 * carry w 8 ≤ w 7 + carry w 7 ∧
    w 7 + carry w 7 ≤ 10 * carry w 8 + 9 at lw7
  have bw7 := back_bounds w Q 7 hw (by omega)
  change 10 * backCarry w Q 7 ≤ w 7 + backCarry w Q 8 ∧
    w 7 + backCarry w Q 8 ≤ 10 * backCarry w Q 7 + 9 at bw7
  have qw7 := hw.2.2.1 7 (by omega)
  have cw8 := carry_bounded w Q hw.2.2.1 8 (by omega)
  have dw8 := backCarry_bounded w Q 8 hw.2.2.1
  have lv6 := low_bounds v 6
  change 10 * carry v 7 ≤ v 6 + carry v 6 ∧
    v 6 + carry v 6 ≤ 10 * carry v 7 + 9 at lv6
  have bv6 := back_bounds v Q 6 hv (by omega)
  change 10 * backCarry v Q 6 ≤ v 6 + backCarry v Q 7 ∧
    v 6 + backCarry v Q 7 ≤ 10 * backCarry v Q 6 + 9 at bv6
  have qv6 := hv.2.2.1 6 (by omega)
  have cv7 := carry_bounded v Q hv.2.2.1 7 (by omega)
  have dv7 := backCarry_bounded v Q 7 hv.2.2.1
  have lv7 := low_bounds v 7
  change 10 * carry v 8 ≤ v 7 + carry v 7 ∧
    v 7 + carry v 7 ≤ 10 * carry v 8 + 9 at lv7
  have bv7 := back_bounds v Q 7 hv (by omega)
  change 10 * backCarry v Q 7 ≤ v 7 + backCarry v Q 8 ∧
    v 7 + backCarry v Q 8 ≤ 10 * backCarry v Q 7 + 9 at bv7
  have qv7 := hv.2.2.1 7 (by omega)
  have cv8 := carry_bounded v Q hv.2.2.1 8 (by omega)
  have dv8 := backCarry_bounded v Q 8 hv.2.2.1
  have ls6 := low_bounds s 6
  change 10 * carry s 7 ≤ s 6 + carry s 6 ∧
    s 6 + carry s 6 ≤ 10 * carry s 7 + 9 at ls6
  have bs6 := back_bounds s Q 6 hs (by omega)
  change 10 * backCarry s Q 6 ≤ s 6 + backCarry s Q 7 ∧
    s 6 + backCarry s Q 7 ≤ 10 * backCarry s Q 6 + 9 at bs6
  have qs6 := hs.2.2.1 6 (by omega)
  have cs7 := carry_bounded s Q hs.2.2.1 7 (by omega)
  have ds7 := backCarry_bounded s Q 7 hs.2.2.1
  have ls7 := low_bounds s 7
  change 10 * carry s 8 ≤ s 7 + carry s 7 ∧
    s 7 + carry s 7 ≤ 10 * carry s 8 + 9 at ls7
  have bs7 := back_bounds s Q 7 hs (by omega)
  change 10 * backCarry s Q 7 ≤ s 7 + backCarry s Q 8 ∧
    s 7 + backCarry s Q 8 ≤ 10 * backCarry s Q 7 + 9 at bs7
  have qs7 := hs.2.2.1 7 (by omega)
  have cs8 := carry_bounded s Q hs.2.2.1 8 (by omega)
  have ds8 := backCarry_bounded s Q 8 hs.2.2.1
  have ew6 := ng_relation w Q 6 hw (by omega) hwng
  change nextColumns w Q 6 + 10 * (carry w 7 + backCarry w Q 6) =
    2 * w 6 + carry w 6 + backCarry w Q 7 at ew6
  rw [hwv 6 (by omega)] at ew6
  have ew7 := ng_relation w Q 7 hw (by omega) hwng
  change nextColumns w Q 7 + 10 * (carry w 8 + backCarry w Q 7) =
    2 * w 7 + carry w 7 + backCarry w Q 8 at ew7
  rw [hwv 7 (by omega)] at ew7
  have ev6 := ng_relation v Q 6 hv (by omega) hvng
  change nextColumns v Q 6 + 10 * (carry v 7 + backCarry v Q 6) =
    2 * v 6 + carry v 6 + backCarry v Q 7 at ev6
  rw [hvs 6 (by omega)] at ev6
  have ev7 := ng_relation v Q 7 hv (by omega) hvng
  change nextColumns v Q 7 + 10 * (carry v 8 + backCarry v Q 7) =
    2 * v 7 + carry v 7 + backCarry v Q 8 at ev7
  rw [hvs 7 (by omega)] at ev7
  have es6 := ng_relation s Q 6 hs (by omega) hsng
  change nextColumns s Q 6 + 10 * (carry s 7 + backCarry s Q 6) =
    2 * s 6 + carry s 6 + backCarry s Q 7 at es6
  rw [hsm 6 (by omega)] at es6
  have es7 := ng_relation s Q 7 hs (by omega) hsng
  change nextColumns s Q 7 + 10 * (carry s 8 + backCarry s Q 7) =
    2 * s 7 + carry s 7 + backCarry s Q 8 at es7
  rw [hsm 7 (by omega)] at es7
  have ex6 := growing_emission_six x P (by omega) hxg
  rw [hxw 6 (by omega), hX.2.2.2] at ex6
  have fx6 := column_equation x 6
  change output x 6 + 10 * carry x 7 = x 6 + carry x 6 at fx6
  have ex7 := growing_emission_seven x P hroom hxg
  rw [hxw 7 hroom] at ex7
  have fx7 := column_equation x 7
  change output x 7 + 10 * carry x 8 = x 7 + carry x 7 at fx7
  have rx6 := back_column_equation x P 6 hx.2.2.2.1 (by omega)
  change backOutput x P 6 + 10 * backCarry x P 6 =
    x 6 + backCarry x P 7 at rx6
  have ox7 := output_bounded x 7
  simp only [hX.1, hX.2.2.1] at lx6 bx6 fx6 rx6
  simp only [hW.1, hW.2] at lw6 bw6 ew6
  simp only [hV.1, hV.2] at lv6 bv6 ev6
  simp only [hS.1, hS.2] at ls6 bs6 es6
  have hv7 : carry v 7 = 0 := by omega
  have hs7 : carry s 7 = 1 := by omega
  have hx9 : 9 ≤ x 6 := by omega
  have hwSet : w 6 = 1 ∨ w 6 = 2 ∨ w 6 = 3 ∨ w 6 = 4 ∨ w 6 = 9 := by omega
  have hxSet : x 6 = 9 ∨ x 6 = 11 ∨ x 6 = 12 ∨ x 6 = 13 ∨ x 6 = 14 := by omega
  have hNotNine : m 6 ≠ 9 := by
    intro hNine
    have hx13 : x 6 = 13 := by omega
    have hwl7 : carry w 7 = 0 := by omega
    have hwb7 : backCarry w Q 7 = 0 := by omega
    have hvb7 : backCarry v Q 7 = 0 := by omega
    have hsb7 : backCarry s Q 7 = 0 := by omega
    have hSmall := zero_cuts_make_small w v s Q hw hv hs hQ hwng hvng
      (hwv 7 hQ) (hvs 7 hQ) hwl7 hwb7 hv7 hvb7 hsb7
    omega
  refine ⟨hxSet, hwSet, hNotNine, ?_, ?_⟩
  · intro hZero
    have hx11 : x 6 = 11 := by omega
    have hw1' : w 6 = 1 := by omega
    have hv4' : v 6 = 4 := by omega
    have hs9 : s 6 = 9 := by omega
    have hxl7 : carry x 7 = 1 := by omega
    have hwl7 : carry w 7 = 0 := by omega
    have hwb7 : backCarry w Q 7 = 1 := by omega
    have hvb7 : backCarry v Q 7 = 1 := by omega
    have hsb7 : backCarry s Q 7 = 1 := by omega
    have hwUpper : w 7 ≤ 11 := by omega
    have hw9 : w 7 = 9 := by omega
    have hwl8 : carry w 8 = 0 := by omega
    have hwb8 : backCarry w Q 8 = 1 := by omega
    have hv9 : v 7 = 9 := by omega
    have hvl8 : carry v 8 = 0 := by omega
    have hvb8 : backCarry v Q 8 = 1 := by omega
    have hs9' : s 7 = 9 := by omega
    have hsl8 : carry s 8 = 1 := by omega
    have hsb8 : backCarry s Q 8 = 1 := by omega
    have hm0 : m 7 = 0 := by omega
    have hxl8 : carry x 8 = backCarry x P 7 := by omega
    have hx7 : x 7 = 7 + 9 * backCarry x P 7 := by omega
    exact ⟨hx11, hw1', hv4', hs9, hw9, hv9, hs9', hm0,
      hx7, hxl8, hwl8, hvl8, hsl8, hwb8, hvb8, hsb8⟩
  · intro hx14
    have hw4' : w 6 = 4 := by omega
    have hv9 : v 6 = 9 := by omega
    have hs18 : s 6 = 18 := by omega
    have hxl7 : carry x 7 = 1 := by omega
    have hwl7 : carry w 7 = 0 := by omega
    have hwb7 : backCarry w Q 7 = 0 := by omega
    have hvb7 : backCarry v Q 7 = 0 := by omega
    have hwUpper : w 7 ≤ 4 := by omega
    have hw4 : w 7 = 4 := by omega
    have hxb7 : backCarry x P 7 = 0 := by omega
    have hx9' : x 7 = 9 := by omega
    have hxl8 : carry x 8 = 1 := by omega
    have hxb8 : backCarry x P 8 = 0 := by omega
    have hwl8 : carry w 8 = 0 := by omega
    have hvAt : v 7 = 8 + backCarry w Q 8 := by omega
    have hvl8 : carry v 8 = 0 := by omega
    have hsAt : s 7 = 16 + 2 * backCarry w Q 8 + backCarry v Q 8 := by omega
    have hsb7 : backCarry s Q 7 = 1 := by omega
    have hsl8 : carry s 8 = 1 := by omega
    have hm18 : m 6 = 18 := by omega
    have hmAt : m 7 = 13 + 4 * backCarry w Q 8 +
        2 * backCarry v Q 8 + backCarry s Q 8 := by omega
    have hBits : backCarry w Q 8 + backCarry v Q 8 ≤ 1 := by omega
    have hmBounds : 13 ≤ m 7 ∧ m 7 ≤ 18 := by omega
    exact ⟨hm18, hx9', hw4, hxb7, hxb8, hxl8, hwl8, hvl8, hsl8,
      hvAt, hsAt, hmAt, hBits, hmBounds.1, hmBounds.2⟩

#print axioms residual_third_column_seven
end P196.Direct196Nongrowth.ResidualThirdColumnSeven
