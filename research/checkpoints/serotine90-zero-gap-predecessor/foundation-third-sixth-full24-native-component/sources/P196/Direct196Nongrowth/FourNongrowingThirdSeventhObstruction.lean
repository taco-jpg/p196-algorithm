import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization CarryHistory DecimalZeroGap

namespace P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction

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

private theorem thirteen_six_cut (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 < L) (hng : carry q L = 0)
    (hq : q 5 = 13) (hlow : carry q 5 = 0)
    (hnext : nextColumns q L 5 = 6) :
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

private theorem six_thirteen_cut (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 < L) (hng : carry q L = 0)
    (hq : q 5 = 6) (hlow : carry q 5 = 1)
    (hnext : nextColumns q L 5 = 13) :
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

private theorem three_row_seventh_small
    (w v s : Nat → Nat) (L : Nat)
    (hw : Admissible L w) (hv : Admissible L v) (hs : Admissible L s)
    (hL : 6 < L) (hwng : carry w L = 0) (hvng : carry v L = 0)
    (hwv : nextColumns w L 6 = v 6) (hvs : nextColumns v L 6 = s 6)
    (hwl : carry w 6 = 1) (hwb : backCarry w L 6 = 0)
    (hvl : carry v 6 = 0) (hvb : backCarry v L 6 = 0)
    (hsb : backCarry s L 6 = 0) : w 6 ≤ 1 := by
  have ew := column_equation w 6
  change output w 6 + 10 * carry w 7 = w 6 + carry w 6 at ew
  have bw := back_column_equation w L 6 hw.2.2.2.1 hL
  change backOutput w L 6 + 10 * backCarry w L 6 =
    w 6 + backCarry w L 7 at bw
  have ev := column_equation v 6
  change output v 6 + 10 * carry v 7 = v 6 + carry v 6 at ev
  have bv := back_column_equation v L 6 hv.2.2.2.1 hL
  change backOutput v L 6 + 10 * backCarry v L 6 =
    v 6 + backCarry v L 7 at bv
  have bs := back_column_equation s L 6 hs.2.2.2.1 hL
  change backOutput s L 6 + 10 * backCarry s L 6 =
    s 6 + backCarry s L 7 at bs
  have ow := output_bounded w (L - 1 - 6)
  have ov := output_bounded v (L - 1 - 6)
  have os := output_bounded s (L - 1 - 6)
  change backOutput w L 6 ≤ 9 at ow
  change backOutput v L 6 ≤ 9 at ov
  change backOutput s L 6 ≤ 9 at os
  have ewv := ng_emission w L 6 hwng
  have evs := ng_emission v L 6 hvng
  simp only [hwv, hvs, hwl, hwb, hvl, hvb, hsb] at ew bw ev bv bs ewv evs
  omega

private theorem growing_last_large (x : Nat → Nat) (P : Nat)
    (hx : Admissible P x) (hP : 6 < P) (hg : carry x P = 1)
    (hfive : nextColumns x P 5 = 13)
    (hlast : x 5 = 18 ∨ (x 4 = 4 ∧ x 5 = 9)) :
    8 ≤ nextColumns x P 6 := by
  have ee6 := growing_emission_six x P hP hg
  have eb5 := back_column_equation x P 5 hx.2.2.2.1 (by omega)
  change backOutput x P 5 + 10 * backCarry x P 5 =
    x 5 + backCarry x P 6 at eb5
  have hbb5 := backCarry_bounded x P 5 hx.2.2.1
  rcases hlast with h18 | ⟨h4,h9⟩
  · simp only [h18] at eb5
    omega
  · have ef4 := column_equation x 4
    change output x 4 + 10 * carry x 5 = x 4 + carry x 4 at ef4
    have ef5 := column_equation x 5
    change output x 5 + 10 * carry x 6 = x 5 + carry x 5 at ef5
    have eb4 := back_column_equation x P 4 hx.2.2.2.1 (by omega)
    change backOutput x P 4 + 10 * backCarry x P 4 =
      x 4 + backCarry x P 5 at eb4
    have ee5 := growing_emission_five x P hP hg
    have hl4 := carry_bounded x P hx.2.2.1 4 (by omega)
    have ho5 := output_bounded x (P - 1 - 5)
    change backOutput x P 5 ≤ 9 at ho5
    simp only [h4, h9, hfive] at ef4 ef5 eb4 eb5 ee5
    omega

theorem third_sixth_history_impossible
    (x w v s : Nat → Nat) (P Q : Nat)
    (hx : Admissible P x) (hw : Admissible Q w)
    (hv : Admissible Q v) (hs : Admissible Q s)
    (hroom : 6 < P) (hwidth : Q = P + 1)
    (hxg : carry x P = 1) (hwng : carry w Q = 0)
    (hvng : carry v Q = 0) (hsng : carry s Q = 0)
    (hxw : ∀ i, i < P → nextColumns x P i = w i)
    (hwv : ∀ i, i < Q → nextColumns w Q i = v i)
    (hvs : ∀ i, i < Q → nextColumns v Q i = s i)
    (hsm5 : nextColumns s Q 5 = 6)
    (hwp : [w 0,w 1,w 2,w 3,w 4,w 5] = [1,6,8,5,6,13])
    (hvp : [v 0,v 1,v 2,v 3,v 4,v 5] = [2,12,16,10,13,6])
    (hsp : [s 0,s 1,s 2,s 3,s 4,s 5] = [5,5,14,2,7,13])
    (hxlast : x 5 = 18 ∨ (x 4 = 4 ∧ x 5 = 9)) : False := by
  have hQ : 6 < Q := by omega
  change [w 0,w 1,w 2,w 3,w 4,w 5] = [1,6,8,5,6,13] at hwp
  change [v 0,v 1,v 2,v 3,v 4,v 5] = [2,12,16,10,13,6] at hvp
  change [s 0,s 1,s 2,s 3,s 4,s 5] = [5,5,14,2,7,13] at hsp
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
  have hW := thirteen_six_cut w Q hw hQ hwng hw5 hwl5
    ((hwv 5 (by omega)).trans hv5)
  have hV := six_thirteen_cut v Q hv hQ hvng hv5 hvl5
    ((hvs 5 (by omega)).trans hs5)
  have hS := thirteen_six_cut s Q hs hQ hsng hs5 hsl5 hsm5
  have hSmall := three_row_seventh_small w v s Q hw hv hs hQ hwng hvng
    (hwv 6 hQ) (hvs 6 hQ) hW.1 hW.2 hV.1 hV.2 hS.2
  have hLarge := growing_last_large x P hx hroom hxg
    ((hxw 5 (by omega)).trans hw5) hxlast
  have hJoin := hxw 6 hroom
  omega

#print axioms third_sixth_history_impossible
end P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction
