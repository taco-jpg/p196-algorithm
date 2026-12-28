import P196.Foundations.LychrelDigitSums
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile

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

private theorem ten_seventeen_four_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 17)
    (h2 : nextColumns p L 2 = 4) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 8 ∧ p 2 = 12 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0 := by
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
    obtain ⟨hp2,hl3,hh3⟩ := ng_zero_one_up_to_eight
      (p 2) 4 (carry p 3) (carry p (L-3)) (by decide)
      (ng_cell p L 2 0 1 4 ha (by omega) hng hl2 hh2 h2)
    have hp212 : p 2 = 12 := by
      simpa only [Nat.reduceDiv,Nat.reduceAdd] using hp2
    have hh30 : carry p (L-3) = 0 := by
      simpa only [Nat.reduceMod] using hh3
    exact ⟨hng,hp0,hp18,hp212,hl1,hl2,hl3,hh1,hh2,hh30⟩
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

private theorem two_fourteen_five_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 2)
    (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 5) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 7 ∧ p 2 = 2 := by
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
    obtain ⟨hp2,_hl3,_hh3⟩ := ng_zero_zero _ 5 _ _
      (ng_cell p L 2 0 0 5 ha (by omega) hng hl2 hh20 h2)
    have hp22 : p 2 = 2 := by simpa only [Nat.reduceDiv] using hp2
    exact ⟨hng,hp01,hp17,hp22⟩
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

private theorem actual_two_fourteen_five_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 2)
    (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 5) : False := by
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
  have hk : 0 < k := by omega
  obtain ⟨r,L,hr,har,hL,hwidth,hcols⟩ :=
    previous_wide k W d hk hcanon hW5
  obtain ⟨hng,hr0,hr1,hr2⟩ :=
    two_fourteen_five_predecessor (columnSum r L) L har (by omega)
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  subst L
  have htail :=
    P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      (k-1) r W hr hr0
  have hpositive : 0 < columnSum r W 1 := by omega
  have hbound := (htail.2.2.2 hpositive).1
  rw [hr1,hr2] at hbound
  omega
private theorem ng_one_zero_twelve
    (x a b : Nat) (hn : NgCell x 1 0 12 a b) :
    x = 5 ∧ a = 0 ∧ b = 1 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  exact ⟨by omega, by omega, by omega⟩

private theorem five_eight_twelve_nongrowing
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 12) :
    p 0 = 2 ∧ p 1 = 14 ∧ p 2 = 5 := by
  have hl0 : carry p 0 = 0 := rfl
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
  obtain ⟨hp2,_hl3,_hh3⟩ := ng_one_zero_twelve _ _ _
    (ng_cell p L 2 1 0 12 ha (by omega) hng hl2 hh20 h2)
  exact ⟨hp02,hp114,hp2⟩
private theorem growing_five_eight_second
    (x a b c : Nat) (hx : x ≤ 18)
    (_ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hlo : a = (x+1)/10) (hhi : b = (x+c)/10)
    (he : 8 = (x+1)%10+(14+b)%10) :
    x = 3+9*a ∧ b = a := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with rfl | rfl <;>
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at * <;>
    exact ⟨by omega,by omega⟩
private theorem growing_five_eight_twelve_third
    (x z t h w : Nat) (hx : x ≤ 18)
    (hz : z ≤ 1) (_ht : t ≤ 1) (hh : h ≤ 1) (hw : w ≤ 1)
    (hlo : t = (x+z)/10) (hhi : h = (x+w)/10)
    (he : 12 = (x+z)%10+(3+9*z+h)%10) :
    x = 9+9*t ∧ h = t ∧ z ≤ t ∧ (t = 0 → w = 0) := by
  have hzCases : z = 0 ∨ z = 1 := by omega
  have hhCases : h = 0 ∨ h = 1 := by omega
  rcases hzCases with rfl | rfl <;>
    rcases hhCases with rfl | rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at *
  all_goals
    refine ⟨by omega,by omega,by omega,?_⟩
    intro hzero
    omega
private theorem growing_five_eight_twelve_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 12) :
    ∃ z t h : Nat, z ≤ 1 ∧ t ≤ 1 ∧ h ≤ 1 ∧ z ≤ t ∧
      p 0 = 14 ∧ p 1 = 3+9*z ∧ p 2 = 9+9*t ∧
      carry p 1 = 1 ∧ carry p 2 = z ∧ carry p 3 = t ∧
      carry p (L-1) = z ∧ carry p (L-2) = t ∧ carry p (L-3) = h ∧
      (t = 0 → h = 0) := by
  obtain ⟨hp0,hl1⟩ := growing_head_small
    (p 0) (carry p 1) (carry p (L-1)) 5 (by decide) (by decide)
    (growing_head p L 5 ha hg h0)
  have hp014 : p 0 = 14 := by simpa only [Nat.reduceAdd] using hp0
  have hz := carry_bounded p L ha.2.2.1 2 (by omega)
  have ht := carry_bounded p L ha.2.2.1 3 (by omega)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hh := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hlo2 : carry p 2 = (p 1+1)/10 := by
    simpa only [Nat.reduceAdd,hl1] using
      (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
  have hhi2 : carry p (L-1) = (p 1+carry p (L-2))/10 := by
    simpa only [Nat.reduceAdd] using high_transition p L 1 ha (by omega)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
  rw [h1,hp014,hl1] at he1
  obtain ⟨hp1,hh1⟩ := growing_five_eight_second
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hz hb hc hlo2 hhi2 he1
  have hlo3 : carry p 3 = (p 2+carry p 2)/10 := by
    simpa only [Nat.reduceAdd] using
      (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
  have hhi3 : carry p (L-2) = (p 2+carry p (L-3))/10 := by
    simpa only [Nat.reduceAdd] using high_transition p L 2 ha (by omega)
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
  rw [h2,hp1] at he2
  obtain ⟨hp2,hh2,hzt,hzero⟩ := growing_five_eight_twelve_third
    (p 2) (carry p 2) (carry p 3) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hz ht hc hh hlo3 hhi3 he2
  exact ⟨carry p 2,carry p 3,carry p (L-3),hz,ht,hh,hzt,
    hp014,hp1,hp2,hl1,rfl,rfl,hh1,hh2,rfl,hzero⟩
theorem actual196_ten_seventeen_four_incoming_profile
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 10)
    (h1 : columnSum d W 1 = 17)
    (h2 : columnSum d W 2 = 4) :
    6 ≤ W ∧ ∃ p q : Nat → Nat, ∃ z t h : Nat,
      z ≤ 1 ∧ t ≤ 1 ∧ h ≤ 1 ∧ z ≤ t ∧
      Canonical (orbit 196 (k-1)) p W ∧
      Canonical (orbit 196 (k-2)) q (W-1) ∧
      Admissible W (columnSum p W) ∧
      Admissible (W-1) (columnSum q (W-1)) ∧ 5 ≤ W-1 ∧
      carry (columnSum p W) W = 0 ∧
      carry (columnSum q (W-1)) (W-1) = 1 ∧
      nextWidth (columnSum p W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p W) W i = columnSum d W i) ∧
      nextWidth (columnSum q (W-1)) (W-1) = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum q (W-1)) (W-1) i = columnSum p W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2] = [5,8,12] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,
        carry (columnSum p W) 2,carry (columnSum p W) 3] = [0,0,0,1] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
        carry (columnSum p W) (W-2),carry (columnSum p W) (W-3)] = [0,0,1,0] ∧
      [columnSum q (W-1) 0,columnSum q (W-1) 1,columnSum q (W-1) 2] =
        [14,3+9*z,9+9*t] ∧
      [carry (columnSum q (W-1)) 0,carry (columnSum q (W-1)) 1,
        carry (columnSum q (W-1)) 2,carry (columnSum q (W-1)) 3] = [0,1,z,t] ∧
      [carry (columnSum q (W-1)) (W-1),carry (columnSum q (W-1)) ((W-1)-1),
        carry (columnSum q (W-1)) ((W-1)-2),carry (columnSum q (W-1)) ((W-1)-3)] = [1,z,t,h] ∧
      (t = 0 → h = 0) ∧
      (W-1 = 5 → t = 1 ∧ h = z) ∧
      (W-1 = 6 → h = t) := by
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
  obtain ⟨p,L,hp,hap,hL,hwidthP,hcolsP⟩ :=
    previous_wide k W d (by omega) hcanon hW5
  obtain ⟨hngp,hp0,hp1,hp2,hpl1,hpl2,hpl3,hph1,hph2,hph3⟩ :=
    ten_seventeen_four_predecessor (columnSum p L) L hap (by omega)
      ((hcolsP 0 (by omega)).trans h0)
      ((hcolsP 1 (by omega)).trans h1)
      ((hcolsP 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hngp] using hwidthP
  subst L
  obtain ⟨q,M,hq,haq,hM,hwidthQ,hcolsQ⟩ :=
    previous_wide (k-1) W p (by omega) hp hW5
  have hout0 := (hcolsQ 0 (by omega)).trans hp0
  have hout1 := (hcolsQ 1 (by omega)).trans hp1
  have hout2 := (hcolsQ 2 (by omega)).trans hp2
  have hnotng : carry (columnSum q M) M ≠ 0 := by
    intro hngq
    obtain ⟨hq0,hq1,hq2⟩ :=
      five_eight_twelve_nongrowing (columnSum q M) M haq (by omega)
        hngq hout0 hout1 hout2
    exact actual_two_fourteen_five_impossible ((k-1)-1) M q hq hq0 hq1 hq2
  have hgq : carry (columnSum q M) M = 1 := by
    have hb := carry_bounded (columnSum q M) M haq.2.2.1 M (Nat.le_refl M)
    omega
  have hMWg : M+1 = W := by
    simpa only [nextWidth,hgq,Nat.one_ne_zero,if_false] using hwidthQ
  have hMW : M = W-1 := by omega
  subst M
  obtain ⟨z,t,h,hz,ht,hh,hzt,hq0,hq1,hq2,hql1,hql2,hql3,hqh1,hqh2,hqh3,hzero⟩ :=
    growing_five_eight_twelve_profile (columnSum q (W-1)) (W-1) haq (by omega)
      hgq hout0 hout1 hout2
  have hqWide : 5 ≤ W-1 := by
    apply Decidable.byContradiction
    intro hsmall
    have heq : W-1 = 4 := by omega
    have hs := columnSum_symmetric q (W-1) 1 (by omega)
    have hi : (W-1)-1-1 = 2 := by omega
    rw [hi,hq1,hq2] at hs
    omega
  have hW6 : 6 ≤ W := by omega
  have hfive : W-1 = 5 → t = 1 ∧ h = z := by
    intro hw
    have hcenter : columnSum q (W-1) 2 = 2*q 2 := by
      rw [hw]
      simpa only [Nat.reduceMul,Nat.reduceAdd] using odd_center_input q 2
    have hi : (W-1)-3 = 2 := by omega
    have hsame := hqh3
    rw [hi,hql2] at hsame
    exact ⟨by omega,hsame.symm⟩
  have hsix : W-1 = 6 → h = t := by
    intro hw
    have hi : (W-1)-3 = 3 := by omega
    have hsame := hqh3
    rw [hi,hql3] at hsame
    exact hsame.symm
  have htime : (k-1)-1 = k-2 := by omega
  have hqcanon : Canonical (orbit 196 (k-2)) q (W-1) := by
    simpa only [htime] using hq
  have hpl0 : carry (columnSum p W) 0 = 0 := rfl
  have hql0 : carry (columnSum q (W-1)) 0 = 0 := rfl
  refine ⟨hW6,p,q,z,t,h,hz,ht,hh,hzt,hp,hqcanon,hap,haq,hqWide,
    hngp,hgq,hwidthP,hcolsP,hwidthQ,hcolsQ,?_,?_,?_,?_,?_,?_,hzero,hfive,hsix⟩
  · simp only [hp0,hp1,hp2]
  · simp only [hpl0,hpl1,hpl2,hpl3]
  · simp only [hngp,hph1,hph2,hph3]
  · simp only [hq0,hq1,hq2]
  · simp only [hql0,hql1,hql2,hql3]
  · simp only [hgq,hqh1,hqh2,hqh3]

#print axioms P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile.actual196_ten_seventeen_four_incoming_profile

end P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile
