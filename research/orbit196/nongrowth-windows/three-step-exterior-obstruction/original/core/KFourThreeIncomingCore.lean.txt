import P196.Foundations.LychrelDigitSums

/-!
A three-incoming-step obstruction from six exact exterior digits.
Every carry is the recursive carry of the canonical source column word.
The width lower bound is derived from the six target digits; no room or
chosen predecessor allocation is a hypothesis of the main theorem.

SOURCE_ONLY_UNCOMPILED. The private canonical bridge below is the literal
Foundation composition already used by PalindromeBridge.canonical_unique,
with only its private name changed. No historical object is transferred.
-/
namespace Direct196Nongrowth.KFourThreeIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

private theorem canonical_match {n : Nat} {d e : Nat → Nat} {L W : Nat}
    (hd : Canonical n d L) (he : Canonical n e W) :
    L = W ∧ ∀ i, i < L → d i = e i := by
  have hL := DecimalQuantitativeMass.decimalLength_of_canonical n d L hd
  have hW := DecimalQuantitativeMass.decimalLength_of_canonical n e W he
  have hwidth : L = W := hL.symm.trans hW
  refine ⟨hwidth, ?_⟩
  clear hL hW
  subst W
  exact value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)

private theorem no_overflow_of_leading
    {n P L W : Nat} {d e : Nat → Nat}
    (hsource : Canonical n d L) (htarget : Canonical P e W)
    (hstep : step n = P) (hlead : 1 < e (W - 1)) :
    carry (columnSum d L) L = 0 := by
  rcases actual_overflow_cases d L hsource.2.1 with hc | hc
  · exact hc
  · have hnext : Canonical P (extended (columnSum d L) L) (L + 1) := by
      rw [← hstep]
      exact canonical_next_overflow n d L hsource hc
    obtain ⟨hwidth, hdigit⟩ := canonical_match hnext htarget
    have heL : 1 < e L := by
      simpa only [← hwidth, Nat.add_sub_cancel] using hlead
    have hlast := hdigit L (by omega)
    simp only [extended, Nat.lt_irrefl, if_false, hc] at hlast
    omega

private theorem source_positive (n N : Nat) (hN : 0<N)
    (hstep : step n=N) : 0<n := by
  cases n with
  | zero =>
      have hz : step 0=0 := by decide
      omega
  | succ n => omega

private theorem target_width_six (W : Nat) (b : Nat → Nat)
    (hW : 0<W) (h0 : b 0=2) (hN : b (W-1)=3)
    (hR1 : b (W-2)=2) (h2 : b 2=5) (hR2 : b (W-3)=4) :
    6≤W := by
  by_cases h : 6≤W
  · exact h
  · have hc : W=1 ∨ W=2 ∨ W=3 ∨ W=4 ∨ W=5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · change b 0=3 at hN
      omega
    · change b 0=4 at hR2
      omega
    · change b 0=4 at hR2
      omega
    · change b 2=2 at hR1
      omega
    · change b 2=4 at hR2
      omega

private theorem ng_outer (n W : Nat) (d e : Nat → Nat)
    (hd : Canonical n d W) (hng : carry (columnSum d W) W=0)
    (hout : ∀ i, i<W → output (columnSum d W) i=e i) :
    columnSum d W 0=e 0 ∧ 0<e 0 ∧
    e (W-1)=e 0+carry (columnSum d W) (W-1) ∧
    carry (columnSum d W) 1=0 := by
  have hW : 0 < W := hd.1
  have hs := columnSum_symmetric d W 0 hd.1
  simp only [Nat.sub_zero] at hs
  have heq := column_equation (columnSum d W) (W-1)
  rw [show W-1+1=W by omega, hng, Nat.mul_zero, Nat.add_zero,
    hout (W-1) (by omega), ← hs] at heq
  have he : e (W-1)≤9 := by
    rw [← hout (W-1) (by omega)]
    exact output_bounded _ _
  have hsmall : columnSum d W 0<10 := by omega
  have hunit : columnSum d W 0=e 0 := by
    have hu := hout 0 hd.1
    simpa only [output, carry, Nat.add_zero, Nat.mod_eq_of_lt hsmall] using hu
  have hpos : 0<columnSum d W 0 := by
    have hlead := hd.2.2.1
    change 0<d 0+d (W-1)
    omega
  have hc : carry (columnSum d W) 1=0 := by
    simp only [carry, Nat.add_zero, Nat.div_eq_of_lt hsmall]
  exact ⟨hunit, by omega, by omega, hc⟩

private theorem growing_units_one_scalar (s c out : Nat)
    (hs : s≤18) (hc : c≤1) (hu : s%10=1)
    (heq : out+10=s+c) : out=1 ∨ out=2 := by
  have hpair : s=1 ∨ s=11 := by omega
  rcases hpair with h | h
  · omega
  · omega

private theorem growing_units_one_second
    (n N L W : Nat) (d e : Nat → Nat)
    (hs : Canonical n d L) (ht : Canonical N e W)
    (hstep : step n=N) (hg : carry (columnSum d L) L=1)
    (hunit : e 0=1) : e (W-2)=1 ∨ e (W-2)=2 := by
  have hL : 0 < L := hs.1
  have hn : Canonical N (extended (columnSum d L) L) (L+1) := by
    rw [← hstep]
    exact canonical_next_overflow n d L hs hg
  obtain ⟨hwidth, hdigits⟩ := canonical_match hn ht
  subst W
  have hzero := hdigits 0 (by omega)
  simp only [extended, hs.1, if_true, output, carry, Nat.add_zero] at hzero
  have hunits : columnSum d L 0%10=1 := hzero.trans hunit
  have hsym := columnSum_symmetric d L 0 hs.1
  simp only [Nat.sub_zero] at hsym
  have heq := column_equation (columnSum d L) (L-1)
  rw [show L-1+1=L by omega, hg, Nat.mul_one, ← hsym] at heq
  have hc := carry_bounded (columnSum d L) L
    (columnSum_bounded d L hs.2.1) (L-1) (by omega)
  have hq := columnSum_bounded d L hs.2.1 0 hs.1
  have hout := growing_units_one_scalar (columnSum d L 0)
    (carry (columnSum d L) (L-1)) (output (columnSum d L) (L-1))
    hq hc hunits heq
  have htop := hdigits (L-1) (by omega)
  simp only [extended, show L-1<L by omega, if_true] at htop
  rw [show L+1-2=L-1 by omega, ← htop]
  exact hout

private theorem zero_unit_outer (s : Nat) (hs : s≤18)
    (hp : 0<s) (hu : s%10=0) : s=10 := by
  omega

private theorem growing_second_six_ports (q c h a u d : Nat)
    (hc : c≤1) (hh : h≤1) (_ha : a≤1) (hd : d≤9)
    (hpair : u+h=6) (hl : u+10*c=q+1)
    (hr : d+10*h=q+a) : c=h ∧ 4≤d := by
  have hc' : c=0 ∨ c=1 := by omega
  have hh' : h=0 ∨ h=1 := by omega
  rcases hh' with rfl | rfl
  · rcases hc' with rfl | rfl
    · omega
    · omega
  · rcases hc' with rfl | rfl
    · omega
    · omega

/-- A canonical target ending in zero, beginning in one, with second
reflected digit sum six and third reflected digit sum at most three has
no reverse-add predecessor. Width three is allowed; every reflected cut
is derived from the true source width, including possible overlaps. -/
theorem zero_six_small_third_not_in_image
    (Y W : Nat) (y : Nat → Nat) (hy : Canonical Y y W)
    (hW : 3≤W) (hunit : y 0=0) (hlead : y (W-1)=1)
    (hsecond : y 1+y (W-2)=6)
    (hthird : y 2+y (W-3)≤3) : ∀ Z, step Z≠Y := by
  intro Z hstep
  have hpos := value_positive y W hy.1 hy.2.2.1
  rw [hy.2.2.2] at hpos
  obtain ⟨z, K, hz⟩ := canonical_exists Z (source_positive Z Y hpos hstep)
  rcases actual_overflow_cases z K hz.2.1 with hng | hg
  · have hn : Canonical Y (output (columnSum z K)) K := by
      rw [← hstep]
      exact canonical_next_no_overflow Z z K hz hng
    obtain ⟨hwidth, hout⟩ := canonical_match hn hy
    subst K
    have houter := ng_outer Z W z y hz hng hout
    omega
  · have hn : Canonical Y (extended (columnSum z K) K) (K+1) := by
      rw [← hstep]
      exact canonical_next_overflow Z z K hz hg
    obtain ⟨hwidth, hdigit⟩ := canonical_match hn hy
    subst W
    have hK : 2≤K := by omega
    have hfinal : carry (columnSum z K) K=1 := by
      have h := hdigit K (by omega)
      have hyK : y K=1 := by
        simpa only [Nat.add_sub_cancel] using hlead
      simpa only [extended, Nat.lt_irrefl, if_false, hyK] using h
    have hout : ∀ i, i<K → output (columnSum z K) i=y i := by
      intro i hi
      have h := hdigit i (by omega)
      simpa only [extended, hi, if_true] using h
    have hb := carry_bounded (columnSum z K) K
      (columnSum_bounded z K hz.2.1)
    have hqpos : 0<columnSum z K 0 := by
      have hp := hz.2.2.1
      change 0<z 0+z (K-1)
      omega
    have hu := hout 0 hz.1
    simp only [output, carry, Nat.add_zero, hunit] at hu
    have hq0 : columnSum z K 0=10 := zero_unit_outer _
      (columnSum_bounded z K hz.2.1 0 hz.1) hqpos hu
    have hc1 : carry (columnSum z K) 1=1 := by
      simp only [carry, hq0, Nat.add_zero] <;> decide
    have hs0 := columnSum_symmetric z K 0 hz.1
    simp only [Nat.sub_zero] at hs0
    have htop := column_equation (columnSum z K) (K-1)
    rw [show K-1+1=K by omega, hfinal, Nat.mul_one, ← hs0,
      hq0, hout (K-1) (by omega)] at htop
    have hyh : y (K-1)=carry (columnSum z K) (K-1) := by omega
    have hpair : y 1+carry (columnSum z K) (K-1)=6 := by
      simpa only [show K+1-2=K-1 by omega, hyh] using hsecond
    have hl := column_equation (columnSum z K) 1
    rw [hout 1 (by omega), hc1] at hl
    have hs1 := columnSum_symmetric z K 1 (by omega)
    rw [show K-1-1=K-2 by omega] at hs1
    have hr := column_equation (columnSum z K) (K-2)
    rw [show K-2+1=K-1 by omega, ← hs1, hout (K-2) (by omega)] at hr
    have hports := growing_second_six_ports (columnSum z K 1)
      (carry (columnSum z K) 2) (carry (columnSum z K) (K-1))
      (carry (columnSum z K) (K-2)) (y 1) (y (K-2))
      (hb 2 (by omega)) (hb (K-1) (by omega)) (hb (K-2) (by omega))
      (hy.2.1 (K-2) (by omega)) hpair hl hr
    have hsmall : y 2+y (K-2)≤3 := by
      simpa only [show K+1-3=K-2 by omega] using hthird
    omega

private theorem first_pair_ports (q low back : Nat)
    (_hb : back≤1) (hl : 2+10*low=q) (hr : 3=q+back) :
    q=2 ∧ low=0 ∧ back=1 := by omega

private theorem second_pair_ports (q low back : Nat)
    (hb : back≤1) (hl : 2+10*low=q) (hr : 12=q+back) :
    q=12 ∧ low=1 ∧ back=0 := by omega

private theorem third_pair_ports (q low back : Nat)
    (_hb : back≤1) (hl : 5+10*low=q+1) (hr : 4=q+back) :
    q=4 ∧ low=0 ∧ back=0 := by omega

private theorem even_pair_zero_outer (a q low back lo hi : Nat)
    (hb : back≤1) (hd : hi≤9) (hsum : lo+hi=2*a)
    (hl : lo+10*low=q) (hr : hi=q+back) :
    lo=a ∧ hi=a ∧ q=a ∧ low=0 ∧ back=0 := by omega

private theorem two_incoming_pair_prefix
    (B W X Y : Nat) (b : Nat → Nat) (hB : Canonical B b W)
    (h0 : b 0=2) (hN : b (W-1)=3)
    (h1 : b 1=2) (hR1 : b (W-2)=2)
    (h2 : b 2=5) (hR2 : b (W-3)=4)
    (hX : step X=B) (hY : step Y=X) :
    ∃ y : Nat → Nat, Canonical Y y W ∧ 6≤W ∧
      y 0=0 ∧ y (W-1)=1 ∧
      columnSum y W 1=6 ∧ columnSum y W 2=2 := by
  have hW := target_width_six W b hB.1 h0 hN hR1 h2 hR2
  have hBpos := value_positive b W hB.1 hB.2.2.1
  rw [hB.2.2.2] at hBpos
  obtain ⟨x, L, hx⟩ := canonical_exists X (source_positive X B hBpos hX)
  have hxng := no_overflow_of_leading hx hB hX (by omega)
  have hnx : Canonical B (output (columnSum x L)) L := by
    rw [← hX]
    exact canonical_next_no_overflow X x L hx hxng
  obtain ⟨hxwidth, hxout⟩ := canonical_match hnx hB
  subst L
  have hxb := carry_bounded (columnSum x W) W (columnSum_bounded x W hx.2.1)
  have hx0s := columnSum_symmetric x W 0 (by omega)
  simp only [Nat.sub_zero] at hx0s
  have hx0l := column_equation (columnSum x W) 0
  change output (columnSum x W) 0+10*carry (columnSum x W) 1=
    columnSum x W 0+0 at hx0l
  rw [hxout 0 (by omega), h0, Nat.add_zero] at hx0l
  have hx0r := column_equation (columnSum x W) (W-1)
  rw [show W-1+1=W by omega, hxng, Nat.mul_zero, Nat.add_zero,
    hxout (W-1) (by omega), hN, ← hx0s] at hx0r
  have px0 := first_pair_ports (columnSum x W 0) (carry (columnSum x W) 1)
    (carry (columnSum x W) (W-1)) (hxb (W-1) (by omega)) hx0l hx0r
  have hx1s := columnSum_symmetric x W 1 (by omega)
  rw [show W-1-1=W-2 by omega] at hx1s
  have hx1l := column_equation (columnSum x W) 1
  rw [hxout 1 (by omega), h1, px0.2.1, Nat.add_zero] at hx1l
  have hx1r := column_equation (columnSum x W) (W-2)
  rw [show W-2+1=W-1 by omega, px0.2.2, hxout (W-2) (by omega),
    hR1, ← hx1s] at hx1r
  have px1 := second_pair_ports (columnSum x W 1) (carry (columnSum x W) 2)
    (carry (columnSum x W) (W-2)) (hxb (W-2) (by omega)) hx1l hx1r
  have hx2s := columnSum_symmetric x W 2 (by omega)
  rw [show W-1-2=W-3 by omega] at hx2s
  have hx2l := column_equation (columnSum x W) 2
  rw [hxout 2 (by omega), h2, px1.2.1] at hx2l
  have hx2r := column_equation (columnSum x W) (W-3)
  rw [show W-3+1=W-2 by omega, px1.2.2, Nat.mul_zero, Nat.add_zero,
    hxout (W-3) (by omega), hR2, ← hx2s] at hx2r
  have px2 := third_pair_ports (columnSum x W 2) (carry (columnSum x W) 3)
    (carry (columnSum x W) (W-3)) (hxb (W-3) (by omega)) hx2l hx2r
  have xpair0 : x 0+x (W-1)=2 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using px0.1
  have xpair1 : x 1+x (W-2)=12 := by
    simpa only [columnSum, reflected, show W-1-1=W-2 by omega] using px1.1
  have xpair2 : x 2+x (W-3)=4 := by
    simpa only [columnSum, reflected, show W-1-2=W-3 by omega] using px2.1
  have hXpos := value_positive x W hx.1 hx.2.2.1
  rw [hx.2.2.2] at hXpos
  obtain ⟨y, M, hy⟩ := canonical_exists Y (source_positive Y X hXpos hY)
  have hyng : carry (columnSum y M) M=0 := by
    rcases actual_overflow_cases y M hy.2.1 with hng | hg
    · exact hng
    · have hny : Canonical X (extended (columnSum y M) M) (M+1) := by
        rw [← hY]
        exact canonical_next_overflow Y y M hy hg
      obtain ⟨hwidth, hdigits⟩ := canonical_match hny hx
      have hend := hdigits M (by omega)
      simp only [extended, Nat.lt_irrefl, if_false, hg] at hend
      have hleadX : x (W-1)=1 := by
        rw [← hwidth, Nat.add_sub_cancel]
        exact hend.symm
      have hunitX : x 0=1 := by omega
      have hbad := growing_units_one_second Y X M W y x hy hx hY hg hunitX
      have hxd := hx.2.1 1 (by omega)
      omega
  have hny : Canonical X (output (columnSum y M)) M := by
    rw [← hY]
    exact canonical_next_no_overflow Y y M hy hyng
  obtain ⟨hywidth, hyout⟩ := canonical_match hny hx
  subst M
  have hyouter := ng_outer Y W y x hy hyng hyout
  have hleadX := hx.2.2.1
  have hendsX : x 0=1 ∧ x (W-1)=1 := by omega
  have hyq0 : columnSum y W 0=1 := hyouter.1.trans hendsX.1
  have hyback : carry (columnSum y W) (W-1)=0 := by omega
  have hylo : carry (columnSum y W) 1=0 := hyouter.2.2.2
  have hyb := carry_bounded (columnSum y W) W (columnSum_bounded y W hy.2.1)
  have hy1s := columnSum_symmetric y W 1 (by omega)
  rw [show W-1-1=W-2 by omega] at hy1s
  have hy1l := column_equation (columnSum y W) 1
  rw [hyout 1 (by omega), hylo, Nat.add_zero] at hy1l
  have hy1r := column_equation (columnSum y W) (W-2)
  rw [show W-2+1=W-1 by omega, hyback, Nat.mul_zero, Nat.add_zero,
    hyout (W-2) (by omega), ← hy1s] at hy1r
  have py1 := even_pair_zero_outer 6 (columnSum y W 1) (carry (columnSum y W) 2)
    (carry (columnSum y W) (W-2)) (x 1) (x (W-2))
    (hyb (W-2) (by omega)) (hx.2.1 (W-2) (by omega)) xpair1 hy1l hy1r
  have hy2s := columnSum_symmetric y W 2 (by omega)
  rw [show W-1-2=W-3 by omega] at hy2s
  have hy2l := column_equation (columnSum y W) 2
  rw [hyout 2 (by omega), py1.2.2.2.1, Nat.add_zero] at hy2l
  have hy2r := column_equation (columnSum y W) (W-3)
  rw [show W-3+1=W-2 by omega, py1.2.2.2.2, Nat.mul_zero, Nat.add_zero,
    hyout (W-3) (by omega), ← hy2s] at hy2r
  have py2 := even_pair_zero_outer 2 (columnSum y W 2) (carry (columnSum y W) 3)
    (carry (columnSum y W) (W-3)) (x 2) (x (W-3))
    (hyb (W-3) (by omega)) (hx.2.1 (W-3) (by omega)) xpair2 hy2l hy2r
  have ypair0 : y 0+y (W-1)=1 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using hyq0
  have hleadY := hy.2.2.1
  exact ⟨y, hy, hW, by omega, by omega, py1.2.2.1, py2.2.2.1⟩

/-- The six exterior target digits force two nongrowing incoming steps,
then an impossible growing predecessor. X, Y, and Z are arbitrary supplied
numbers; none is identified with a preferred digit allocation. -/
theorem three_incoming_obstruction
    (B W X Y Z : Nat) (b : Nat → Nat) (hB : Canonical B b W)
    (h0 : b 0=2) (hN : b (W-1)=3)
    (h1 : b 1=2) (hR1 : b (W-2)=2)
    (h2 : b 2=5) (hR2 : b (W-3)=4)
    (hX : step X=B) (hY : step Y=X) (hZ : step Z=Y) : False := by
  obtain ⟨y, hy, hW, hy0, hyN, hy1, hy2⟩ :=
    two_incoming_pair_prefix B W X Y b hB h0 hN h1 hR1 h2 hR2 hX hY
  have hs : y 1+y (W-2)=6 := by
    simpa only [columnSum, reflected, show W-1-1=W-2 by omega] using hy1
  have ht : y 2+y (W-3)≤3 := by
    have h : y 2+y (W-3)=2 := by
      simpa only [columnSum, reflected, show W-1-2=W-3 by omega] using hy2
    omega
  exact zero_six_small_third_not_in_image Y W y hy (by omega) hy0 hyN hs ht Z hZ

/-- The corresponding three-step image statement with the complete
unspecialized canonical-target contract. -/
theorem three_step_image_obstruction
    (B W Z : Nat) (b : Nat → Nat) (hB : Canonical B b W)
    (h0 : b 0=2) (hN : b (W-1)=3)
    (h1 : b 1=2) (hR1 : b (W-2)=2)
    (h2 : b 2=5) (hR2 : b (W-3)=4) :
    step (step (step Z))≠B := by
  intro h
  exact three_incoming_obstruction B W (step (step Z)) (step Z) Z b hB
    h0 hN h1 hR1 h2 hR2 h rfl rfl

#print axioms zero_six_small_third_not_in_image
#print axioms three_incoming_obstruction
#print axioms three_step_image_obstruction

end Direct196Nongrowth.KFourThreeIncomingCore
