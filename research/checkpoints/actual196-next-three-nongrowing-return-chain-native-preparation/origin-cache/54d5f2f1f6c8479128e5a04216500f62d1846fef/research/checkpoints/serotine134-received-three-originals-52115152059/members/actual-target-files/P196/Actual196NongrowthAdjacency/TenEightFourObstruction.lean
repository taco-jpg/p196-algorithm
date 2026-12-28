import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.FiveSmallIncoming
import P196.Direct196Nongrowth.TwoTenTwelveIncoming
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.TenEightFourObstruction

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def NgCell (x lo hi y a b : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b

private theorem ng_cell
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  have hind : L-1-i = L-(i+1) := by omega
  have ht := folded_carry_transition p L i hfit ha.2.2.2.1
  have he := next_column_no_overflow p L i hfit ha.2.2.2.1 hng
  refine ⟨ha.2.2.1 i hfit,
    carry_bounded p L ha.2.2.1 (i+1) (by omega),
    carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1)), ?_, ?_, ?_⟩
  · simpa only [hl] using ht.1
  · simpa only [hind, hh] using ht.2
  · simpa only [hind, hl, hh, hy] using he

private def GrowingHead (x a b y : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  y + 10*a = x+1 ∧ 1 = (x+b)/10

private theorem growing_head
    (p : Nat → Nat) (L y : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) (hy : nextColumns p L 0 = y) :
    GrowingHead (p 0) (carry p 1) (carry p (L-1)) y := by
  have ht := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  have he := next_column_overflow_outer p L ha.1 hg
  refine ⟨ha.2.2.1 0 ha.1,
    carry_bounded p L ha.2.2.1 1 ha.1,
    carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1), ?_, ?_⟩
  · simpa only [hy] using he
  · simpa only [Nat.sub_zero, hg] using ht

private theorem growing_emission
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p)
    (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) :
    nextColumns p L i =
      (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by
  have hprev : i-1 < L := by omega
  have hdelay := folded_delay_update p L (i-1) hprev ha.2.2.2.1
  have hi1 : i-1+1 = i := by omega
  have hi2 : L-1-(i-1) = L-i := by omega
  rw [hi1, hi2] at hdelay
  have he := folded_emission_overflow p L i hfit hg
  rw [hdelay] at he
  exact he

private theorem ng_0_0_10
    (x a b : Nat) (h : NgCell x 0 0 10 a b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_ten (x a b : Nat) (h : GrowingHead x a b 10) :
    x = 9 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2

private theorem ng_s_second
    (x l h a : Nat) (ha : a ≤ 1) (hc : NgCell x 0 0 (8+9*a) l h) :
    x = 4+4*a ∧ l = 0 ∧ h = a := by
  rcases hc with ⟨_hx, _hl, _hh, _hlo, _hhi, _he⟩
  have ha' : a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl <;>
    exact ⟨by omega, by omega, by omega⟩

private theorem growing_s_second
    (x a h : Nat) (hx : x ≤ 18) (_ha : a ≤ 1) (hh : h ≤ 1)
    (hback : 1 = (x+h)/10) (hout : x%10 = 8+9*a) :
    a = 0 ∧ x = 18 := by
  exact ⟨by omega, by omega⟩

private theorem nongrowing_even_third
    (p : Nat → Nat) (L a : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (hng : carry p L = 0) (hl2 : carry p 2 = 0)
    (hh2 : carry p (L-2) = 0) (hout : nextColumns p L 2 = 2*a) :
    p 2 = a := by
  have hi : L-1-2 = L-3 := by omega
  have hback := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).2
  rw [hi,hh2] at hback
  have hlow : carry p 3 = (p 2+carry p 2)/10 := rfl
  rw [hl2] at hlow
  have hhigh := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hthird := carry_bounded p L ha.2.2.1 3 (by omega)
  have he := next_column_no_overflow p L 2 (by omega) ha.2.2.2.1 hng
  simp only [Nat.reduceAdd,hi,hout,hl2,hh2,Nat.add_zero] at he
  omega

private theorem nongrowing_one_zero_third_two
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (hng : carry p L = 0) (hl2 : carry p 2 = 1)
    (hh2 : carry p (L-2) = 0) (hout : nextColumns p L 2 = 2) :
    p 2 = 0 := by
  have hi : L-1-2 = L-3 := by omega
  have hback := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).2
  rw [hi,hh2] at hback
  have hlow : carry p 3 = (p 2+carry p 2)/10 := rfl
  rw [hl2] at hlow
  have hhigh := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hthird := carry_bounded p L ha.2.2.1 3 (by omega)
  have he := next_column_no_overflow p L 2 (by omega) ha.2.2.2.1 hng
  simp only [Nat.reduceAdd,hi,hout,hl2,hh2,Nat.add_zero] at he
  omega

private theorem growing_third_below_delayed
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (hg : carry p L = 1)
    (hsmall : nextColumns p L 2 < (p 1+carry p (L-2))%10) : False := by
  have hi : L-1-1 = L-2 := by omega
  have hd := folded_delay_update p L 1 (by omega) ha.2.2.2.1
  simp only [Nat.reduceAdd,hi] at hd
  have he := folded_emission_overflow p L 2 (by omega) hg
  rw [hd] at he
  omega

private theorem five_four_two_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 2) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 12 ∧ p 2 = 0 := by
  have hcover := Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover
    p L ha (by omega) h0 (Or.inr (Or.inr (Or.inl h1)))
  rcases hcover with ⟨hz,hbound,hhead,hng | hg⟩
  · rcases hng with ⟨hng,hwidth,hp0,hl1,hh1,hl2,hcases⟩
    rcases hcases with ⟨hp10,he⟩ | ⟨hp12,he⟩
    · omega
    · have hh2 : carry p (L-2) = 0 := by omega
      have hp2 := nongrowing_one_zero_third_two p L ha hL hng hl2 hh2 h2
      exact ⟨hng,hp0,hp12,hp2⟩
  · rcases hg with ⟨hg,hwidth,hp0,hl1,hcases⟩
    rcases hcases with ⟨hpzero,hl2,hh1,he⟩ | ⟨hpnine,hl2,hhsame,he⟩
    · omega
    · have hh2 : carry p (L-2) = 0 := by omega
      have hsmall : nextColumns p L 2 < (p 1+carry p (L-2))%10 := by
        simpa only [h2,hpnine,hh2,Nat.add_zero,Nat.reduceMod] using
          (show 2 < 9 by decide)
      exact False.elim (growing_third_below_delayed p L ha hL hg hsmall)

private theorem two_twelve_zero_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 2)
    (h1 : nextColumns p L 1 = 12)
    (h2 : nextColumns p L 2 = 0) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 0 := by
  have hcover := Direct196Nongrowth.TwoTenTwelveIncoming.two_ten_twelve_incoming_cover
    p L ha (by omega) h0 (Or.inr h1)
  rcases hcover with ⟨hactual,hfit,hz,hhead,hng | hg⟩
  · rcases hng with ⟨hng,hwidth,hp0,hl1,hl2,hh1,hh2,hcases⟩
    rcases hcases with ⟨hpfive,he⟩ | ⟨hpsix,he⟩
    · omega
    · have hzout : nextColumns p L 2 = 2*0 := by simpa only [Nat.mul_zero] using h2
      have hp2 := nongrowing_even_third p L 0 ha hL hng hl2 hh2 hzout
      exact ⟨hng,hp0,hpsix,hp2⟩
  · rcases hg with ⟨hg,hwidth,hp0,hl1,hbound,hcases⟩
    rcases hcases with ⟨hp8,hl2,hh1,he⟩ | ⟨hp17,hl2,hh1,he⟩ <;> omega

private theorem ten_eight_four_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 4) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 4 ∧ p 2 = 2 := by
  by_cases hng : carry p L = 0
  · have hl0 : carry p 0 = 0 := rfl
    obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_10 _ _ _
      (ng_cell p L 0 0 0 10 ha (by omega) hng hl0
        (by simpa only [Nat.sub_zero] using hng) h0)
    have hsecond : nextColumns p L 1 = 8+9*0 := by
      simpa only [Nat.mul_zero,Nat.add_zero] using h1
    obtain ⟨hp1,hl2,hh2⟩ := ng_s_second _ _ _ 0 (by decide)
      (ng_cell p L 1 0 0 (8+9*0) ha (by omega) hng hl1 hh1 hsecond)
    have hp14 : p 1 = 4 := by simpa only [Nat.mul_zero,Nat.add_zero] using hp1
    have hthird : nextColumns p L 2 = 2*2 := by simpa only [Nat.reduceMul] using h2
    have hp2 := nongrowing_even_third p L 2 ha hL hng hl2 hh2 hthird
    exact ⟨hng,hp0,hp14,hp2⟩
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1,hh1⟩ := growing_head_ten
      (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 10 ha hg h0)
    have hhigh := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hback := high_transition p L 1 ha (by omega)
    rw [hh1] at hback
    have he := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he
    rw [h1,hp0,hl1,hh1] at he
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he
    obtain ⟨_ha0,hp1⟩ := growing_s_second (p 1) 0 (carry p (L-2))
      (ha.2.2.1 1 (by omega)) (by decide) hhigh hback
      (by simpa only [Nat.mul_zero,Nat.add_zero] using he.symm)
    have hsmall : nextColumns p L 2 < (p 1+carry p (L-2))%10 := by
      rw [h2,hp1]
      omega
    exact False.elim (growing_third_below_delayed p L ha hL hg hsmall)

private theorem previous_wide
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) :
    ∃ r : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧ 4 ≤ L ∧
      nextWidth (columnSum r L) L = W ∧
      ∀ i : Nat, i < W →
        nextColumns (columnSum r L) L i = columnSum d W i := by
  obtain ⟨r,L,hr,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns k W d hk hc
  have ha := NormalizationBridge.canonical_admissible (orbit 196 (k-1)) r L hr
  have hmax : nextWidth (columnSum r L) L ≤ L+1 := by
    unfold nextWidth
    split <;> omega
  exact ⟨r,L,hr,ha,by omega,hwidth,hcols⟩

theorem actual196_ten_eight_four_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 10)
    (h1 : columnSum d W 1 = 8)
    (h2 : columnSum d W 2 = 4) : False := by
  obtain ⟨e,V,he,hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hWV : W = V :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e V he)
  have hW3 : 3 ≤ W := by omega
  have hW5 : 5 ≤ W := by
    by_cases hthree : W = 3
    · have hs := columnSum_symmetric d W 0 (by omega)
      have hi : W-1-0 = 2 := by omega
      rw [hi,h0,h2] at hs
      omega
    · by_cases hfour : W = 4
      · have hs := columnSum_symmetric d W 1 (by omega)
        have hi : W-1-1 = 2 := by omega
        rw [hi,h1,h2] at hs
        omega
      · omega
  have hk3 : 3 ≤ k := by omega
  obtain ⟨r,L,hr,har,hL,hwidthR,hcolsR⟩ :=
    previous_wide k W d (by omega) hcanon hW5
  obtain ⟨hngR,hr0,hr1,hr2⟩ :=
    ten_eight_four_predecessor (columnSum r L) L har (by omega)
      ((hcolsR 0 (by omega)).trans h0)
      ((hcolsR 1 (by omega)).trans h1)
      ((hcolsR 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hngR] using hwidthR
  subst L
  obtain ⟨s,M,hs,has,hM,hwidthS,hcolsS⟩ :=
    previous_wide (k-1) W r (by omega) hr hW5
  obtain ⟨hngS,hs0,hs1,hs2⟩ :=
    five_four_two_predecessor (columnSum s M) M has (by omega)
      ((hcolsS 0 (by omega)).trans hr0)
      ((hcolsS 1 (by omega)).trans hr1)
      ((hcolsS 2 (by omega)).trans hr2)
  have hMW : M = W := by
    simpa only [nextWidth,if_pos hngS] using hwidthS
  subst M
  have htime2 : (k-1)-1 = k-2 := by omega
  rw [htime2] at hs
  obtain ⟨u,N,hu,hau,hN,hwidthU,hcolsU⟩ :=
    previous_wide (k-2) W s (by omega) hs hW5
  obtain ⟨hngU,hu0,hu1,hu2⟩ :=
    two_twelve_zero_predecessor (columnSum u N) N hau (by omega)
      ((hcolsU 0 (by omega)).trans hs0)
      ((hcolsU 1 (by omega)).trans hs1)
      ((hcolsU 2 (by omega)).trans hs2)
  have hNW : N = W := by
    simpa only [nextWidth,if_pos hngU] using hwidthU
  subst N
  have htime3 : (k-2)-1 = k-3 := by omega
  rw [htime3] at hu
  have htail :=
    P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      (k-3) u W hu hu0
  have hpositive : 0 < columnSum u W 1 := by omega
  have hbound := (htail.2.2.2 hpositive).1
  rw [hu1,hu2] at hbound
  omega

#print axioms P196.Actual196NongrowthAdjacency.TenEightFourObstruction.actual196_ten_eight_four_impossible

end P196.Actual196NongrowthAdjacency.TenEightFourObstruction
