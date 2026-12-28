import P196.Foundations.LychrelDigitSums
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction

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

private theorem ten_seventeen_thirteen_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 17)
    (h2 : nextColumns p L 2 = 13) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 8 ∧ p 2 = 16 := by
  by_cases hng : carry p L = 0
  · have hl0 : carry p 0 = 0 := rfl
    obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_10 _ _ _
      (ng_cell p L 0 0 0 10 ha (by omega) hng hl0
        (by simpa only [Nat.sub_zero] using hng) h0)
    have hsecond : nextColumns p L 1 = 8+9*1 := by
      simpa only [Nat.reduceMul,Nat.reduceAdd] using h1
    obtain ⟨hp1,hl2,hh2⟩ := ng_s_second _ _ _ 1 (by decide)
      (ng_cell p L 1 0 0 (8+9*1) ha (by omega) hng hl1 hh1 hsecond)
    have hp18 : p 1 = 8 := by
      simpa only [Nat.reduceMul,Nat.reduceAdd] using hp1
    have hthird := ng_cell p L 2 0 1 13 ha (by omega) hng hl2 hh2 h2
    rcases hthird with ⟨hpx,hl3,hh3,hlo,hhi,he⟩
    exact ⟨hng,hp0,hp18,by omega⟩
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
    obtain ⟨hbit,_⟩ := growing_s_second (p 1) 1 (carry p (L-2))
      (ha.2.2.1 1 (by omega)) (by decide) hhigh hback
      (by simpa only [Nat.reduceMul,Nat.reduceAdd] using he.symm)
    omega

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem ng_zero_zero
    (x y a b : Nat) (hn : NgCell x 0 0 y a b) :
    x = y/2 ∧ a = 0 ∧ b = y%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_zero_one_up_to_eight
    (x u a b : Nat) (_huBound : u ≤ 8) (hn : NgCell x 0 1 u a b) :
    x = 10+u/2 ∧ a = 1 ∧ b = u%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem ng_one_zero_sixteen
    (x a b : Nat) (hn : NgCell x 1 0 16 a b) :
    x = 7 ∧ a = 0 ∧ b = 1 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega, by omega, by omega⟩

private theorem growing_five_eight_delayed_bound
    (x b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hout : 8 = (x+1)%10+(14+b)%10) :
    (x+c)%10 ≤ 4 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at * <;>
    omega

private theorem five_eight_sixteen_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 16) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 14 ∧ p 2 = 7 := by
  by_cases hng : carry p L = 0
  · have hl0 : carry p 0 = 0 := rfl
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 5 _ _
      (ng_cell p L 0 0 0 5 ha (by omega) hng hl0
        (by simpa only [Nat.sub_zero] using hng) h0)
    have hp02 : p 0 = 2 := by simpa only [Nat.reduceDiv] using hp0
    have hh11 : carry p (L-1) = 1 := by
      simpa only [Nat.reduceMod] using hh1
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_one_up_to_eight _ 8 _ _ (by decide)
      (ng_cell p L 1 0 1 8 ha (by omega) hng hl1 hh11 h1)
    have hp114 : p 1 = 14 := by
      simpa only [Nat.reduceDiv,Nat.reduceAdd] using hp1
    have hh20 : carry p (L-2) = 0 := by
      simpa only [Nat.reduceMod] using hh2
    obtain ⟨hp2,_hl3,_hh3⟩ := ng_one_zero_sixteen _ _ _
      (ng_cell p L 2 1 0 16 ha (by omega) hng hl2 hh20 h2)
    exact ⟨hng,hp02,hp114,hp2⟩
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small
      (p 0) (carry p 1) (carry p (L-1)) 5 (by decide) (by decide)
      (growing_head p L 5 ha hg h0)
    have hp014 : p 0 = 14 := by simpa only [Nat.reduceAdd] using hp0
    have hb1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have hc2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hback : carry p (L-1) = (p 1+carry p (L-2))/10 := by
      simpa only [Nat.reduceAdd] using high_transition p L 1 ha (by omega)
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    rw [h1,hp014,hl1] at he1
    have hdelayed := growing_five_eight_delayed_bound
      (p 1) (carry p (L-1)) (carry p (L-2)) hb1 hc2 hback he1
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 =
      (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
    rw [h2] at he2
    have hlow : (p 2+carry p 2)%10 < 10 := Nat.mod_lt _ (by decide)
    exact False.elim (by omega)

private theorem two_fourteen_seven_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 2)
    (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 7) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 7 ∧ p 2 = 3 := by
  by_cases hng : carry p L = 0
  · have hl0 : carry p 0 = 0 := rfl
    obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 2 _ _
      (ng_cell p L 0 0 0 2 ha (by omega) hng hl0
        (by simpa only [Nat.sub_zero] using hng) h0)
    have hp01 : p 0 = 1 := by simpa only [Nat.reduceDiv] using hp0
    have hh10 : carry p (L-1) = 0 := by
      simpa only [Nat.reduceMod] using hh1
    obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 14 _ _
      (ng_cell p L 1 0 0 14 ha (by omega) hng hl1 hh10 h1)
    have hp17 : p 1 = 7 := by simpa only [Nat.reduceDiv] using hp1
    have hh20 : carry p (L-2) = 0 := by
      simpa only [Nat.reduceMod] using hh2
    obtain ⟨hp2,_hl3,_hh3⟩ := ng_zero_zero _ 7 _ _
      (ng_cell p L 2 0 0 7 ha (by omega) hng hl2 hh20 h2)
    have hp23 : p 2 = 3 := by simpa only [Nat.reduceDiv] using hp2
    exact ⟨hng,hp01,hp17,hp23⟩
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0,hl1⟩ := growing_head_small
      (p 0) (carry p 1) (carry p (L-1)) 2 (by decide) (by decide)
      (growing_head p L 2 ha hg h0)
    have hp011 : p 0 = 11 := by simpa only [Nat.reduceAdd] using hp0
    have hb1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
    rw [h1,hp011,hl1] at he1
    have hhigh : (11+carry p (L-1))%10 ≤ 2 := by omega
    have hlow : (p 1+1)%10 < 10 := Nat.mod_lt _ (by decide)
    exact False.elim (by omega)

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

theorem actual196_ten_seventeen_thirteen_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 10)
    (h1 : columnSum d W 1 = 17)
    (h2 : columnSum d W 2 = 13) : False := by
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
    ten_seventeen_thirteen_predecessor (columnSum r L) L har (by omega)
      ((hcolsR 0 (by omega)).trans h0)
      ((hcolsR 1 (by omega)).trans h1)
      ((hcolsR 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hngR] using hwidthR
  subst L
  obtain ⟨s,M,hs,has,hM,hwidthS,hcolsS⟩ :=
    previous_wide (k-1) W r (by omega) hr hW5
  obtain ⟨hngS,hs0,hs1,hs2⟩ :=
    five_eight_sixteen_predecessor (columnSum s M) M has (by omega)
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
    two_fourteen_seven_predecessor (columnSum u N) N hau (by omega)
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

#print axioms P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction.actual196_ten_seventeen_thirteen_impossible

end P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction
