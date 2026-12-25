import P196.NeutralNineCap.EightBulkClosingThirdTen

/-! The opening arithmetic is isolated from the closing proof for a fresh
strict compilation after the original unexplained process kill. -/
namespace NeutralNineCap.EightBulkTwelveOneOpeningArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/- The arithmetic helpers below see only the numerical quantities needed
for their conclusions. The actual opening equations remain in the public API. -/
private theorem first_image_upper (x c L : Nat)
    (hx : x≤18) (hc : c≤1)
    (hL : L=2+(x+c)/10+(x+1)%10) : L≤12 := by
  omega

private theorem small_quotient (a c : Nat)
    (ha : a≤18) (hc : c≤1) : (a+c)/10≤1 := by
  omega

private theorem two_remainders_bound (a b z : Nat)
    (hz : z=a%10+b%10) : z≤18 := by
  omega

private theorem binary_nonzero_one (q : Nat)
    (hq : q≤1) (hn : q≠0) : q=1 := by
  omega

private theorem zero_quotient_right (p V : Nat)
    (hp : p≤1)
    (hV : V=(10+(8+p)/10)%10+9%10) : V=9 := by
  have hd : (8+p)/10=0 := by omega
  simpa only [hd,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hV

private theorem nine_right_border_impossible (q H b : Nat)
    (hH : H=(9+q)%10+9)
    (h3 : (9+q)/10=0)
    (h4 : 4+(H+b)/10+H%10=5) : False := by
  have hq0 : q=0 := by omega
  have hH18 : H=18 := by
    simpa only [hq0,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hH
  have h4' : 4+(18+b)/10+8=5 := by
    simpa only [hH18,Nat.reduceMod] using h4
  omega

private theorem ten_lower_from_quotient (L c : Nat)
    (hc : c≤1) (hq : (L+c)/10=1) (hn : L≠9) : 10≤L := by
  omega

private theorem nine_quotient_carry (c : Nat)
    (hc : c≤1) (hq : (9+c)/10=1) : c=1 := by
  omega

private theorem binary_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  omega

private theorem zero_right_nine_left (c H : Nat)
    (hc : c≤1) (hH : H=((9+c)/10)%10) : H=c := by
  rcases binary_options c hc with h0|h1
  · simpa only [h0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hH
  · simpa only [h1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hH

private theorem small_border_one (H b : Nat)
    (hH : H≤1) (hb : b≤1)
    (h4 : 4+(H+b)/10+H%10=5) : H=1 := by
  have hd : (H+b)/10=0 := by omega
  have hm : H%10=H := Nat.mod_eq_of_lt (by omega)
  rw [hd,hm] at h4
  omega

private theorem one_nine_output_ge_ten (c A : Nat)
    (hc : c≤1) (hA : A=(1+(9+c)/10)%10+9) : 10≤A := by
  have hq : (9+c)/10≤1 := by omega
  have hm : (1+(9+c)/10)%10=1+(9+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm] at hA
  omega

private theorem large_reset_impossible (A c : Nat)
    (hA : 10≤A) (_hc : c≤1) (hreset : (A+c)/10=0) : False := by
  omega

private theorem one_right_zero_left (c H : Nat)
    (hc : c≤1) (hH : H=(1+c/10)%10+1) : H=2 := by
  have hd : c/10=0 := by omega
  simpa only [hd,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hH

private theorem two_border_impossible (b : Nat)
    (h4 : 4+(2+b)/10+2=5) : False := by
  omega

/-- Scalar consequence of the actual opening windows0 through5.
All carries are supplied by those same physical prefixes in the caller. -/
theorem opening_twelve_scalar_min
    (x c0 L c1 z c2 U V c3 K H c4 A c5 : Nat)
    (hx : x≤18) (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1) (hKb : K≤18)
    (hL : L=2+(x+c0)/10+(x+1)%10)
    (hz : z=(L+c1)%10+L%10)
    (hU : U=(8+(L+c1)/10+(z+c2)/10)%10+
      (z+(9+(L+c1)/10)/10)%10)
    (hV : V=(10+(8+(L+c1)/10+(z+c2)/10)/10)%10+
      (9+(L+c1)/10)%10)
    (hK : K=(U+c3)%10+(U+V/10)%10)
    (hH : H=(V+(U+c3)/10)%10+V%10)
    (hA : A=(H+(K+c4)/10)%10+(K+H/10)%10)
    (hborder3 : (V+(U+c3)/10)/10=0)
    (hborder4 : 4+(H+(K+c4)/10)/10+H%10=5)
    (hborder5 : (A+c5)/10=0) : 10≤L := by
  have hLhi : L≤12 := first_image_upper x c0 L hx hc0 hL
  have hq : (L+c1)/10≤1 :=
    small_quotient L c1 (Nat.le_trans hLhi (by decide)) hc1
  have hzhi : z≤18 := two_remainders_bound (L+c1) L z hz
  have hp : (z+c2)/10≤1 := small_quotient z c2 hzhi hc2
  have hq1 : (L+c1)/10=1 := by
    apply binary_nonzero_one ((L+c1)/10) hq
    intro hq0
    have hv9 : V=9 := zero_quotient_right ((z+c2)/10) V hp (by
      simpa only [hq0,Nat.add_zero] using hV)
    exact nine_right_border_impossible ((U+c3)/10) H ((K+c4)/10)
      (by simpa only [hv9,Nat.reduceMod] using hH)
      (by simpa only [hv9] using hborder3) hborder4
  apply ten_lower_from_quotient L c1 hc1 hq1
  intro he9
  have hc11 : c1=1 := nine_quotient_carry c1 hc1 (by
    simpa only [he9] using hq1)
  have hz9 : z=9 := by
    simpa only [he9,hc11,Nat.reduceAdd,Nat.reduceMod] using hz
  rcases binary_options c2 hc2 with hc20|hc21
  · have hu9 : U=9 := by
      simpa only [he9,hc11,hz9,hc20,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hU
    have hv0 : V=0 := by
      simpa only [he9,hc11,hz9,hc20,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hV
    have hh : H=c3 := zero_right_nine_left c3 H hc3 (by
      simpa only [hu9,hv0,Nat.zero_add,Nat.add_zero,Nat.reduceMod] using hH)
    have hkp : (K+c4)/10≤1 := small_quotient K c4 hKb hc4
    have hh1 : H=1 := small_border_one H ((K+c4)/10)
      (by simpa only [hh] using hc3) hkp hborder4
    have hc31 : c3=1 := hh.symm.trans hh1
    have hk9 : K=9 := by
      simpa only [hu9,hv0,hc31,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hK
    have ha : 10≤A := one_nine_output_ge_ten c4 A hc4 (by
      simpa only [hh1,hk9,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] using hA)
    exact large_reset_impossible A c5 ha hc5 hborder5
  · have hu0 : U=0 := by
      simpa only [he9,hc11,hz9,hc21,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hU
    have hv1 : V=1 := by
      simpa only [he9,hc11,hz9,hc21,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hV
    have hh2 : H=2 := one_right_zero_left c3 H hc3 (by
      simpa only [hu0,hv1,Nat.zero_add,Nat.reduceMod] using hH)
    exact two_border_impossible ((K+c4)/10) (by
      simpa only [hh2,Nat.reduceMod] using hborder4)

/-- The lower bound comes from the actual closing pair, while L comes
from the actual first opening image. Their intersection is only16/17/18. -/
theorem closing_opening_twelve_options (x c L : Nat)
    (hx : x≤18) (hc : c≤1) (hclose : 9≤x)
    (hL : L=2+(x+c)/10+(x+1)%10) (hopen : 10≤L) :
    x=16 ∨ x=17 ∨ x=18 := by
  omega

#print axioms opening_twelve_scalar_min
#print axioms closing_opening_twelve_options
end NeutralNineCap.EightBulkTwelveOneOpeningArithmetic
