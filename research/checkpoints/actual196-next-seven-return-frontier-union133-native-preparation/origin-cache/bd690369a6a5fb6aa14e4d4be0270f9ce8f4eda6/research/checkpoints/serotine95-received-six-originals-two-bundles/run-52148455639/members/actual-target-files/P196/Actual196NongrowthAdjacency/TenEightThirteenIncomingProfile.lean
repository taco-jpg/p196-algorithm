import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.FiveSmallIncoming
import P196.Direct196Nongrowth.TwoTenTwelveIncoming
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal

namespace P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile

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


private theorem high_transition
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hfit : i < L) :
    carry p (L-i) = (p i + carry p (L-(i+1)))/10 := by
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2


private theorem ng_0_0_9
    (x a b : Nat) (h : NgCell x 0 0 9 a b) :
    x = 4 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega


private theorem growing_head_nine
    (x a b : Nat) (h : GrowingHead x a b 9) :
    x = 18 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega


private theorem ng_0_1_eighteen_impossible
    (x a b : Nat) (h : NgCell x 0 1 18 a b) : False := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega


private theorem growing_eighteen_second
    (x b c : Nat) (hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hback : b = (x+c)/10)
    (hout : (x+1)%10 + (18+b)%10 = 18) :
    x = 18 ∧ b = 1 := by
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with rfl | rfl
  · omega
  · exact ⟨by omega, rfl⟩

private theorem ng_zero_zero
    (x y a b : Nat) (hn : NgCell x 0 0 y a b) :
    x = y/2 ∧ a = 0 ∧ b = y%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_head_ten (x a b : Nat) (h : GrowingHead x a b 10) :
    x = 9 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_s_second
    (x a h : Nat) (hx : x ≤ 18) (_ha : a ≤ 1) (hh : h ≤ 1)
    (hback : 1 = (x+h)/10) (hout : x%10 = 8+9*a) :
    a = 0 ∧ x = 18 := by
  exact ⟨by omega, by omega⟩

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

private theorem ng_one_zero_six
    (x a b : Nat) (hc : NgCell x 1 0 6 a b) : x = 2 := by
  rcases hc with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem second_growing_thirteen
    (x v w : Nat) (hx : x ≤ 18) (hv : v ≤ 1) (hw : w ≤ 1)
    (hback : v = (x+w)/10)
    (hout : (x+1)%10+(18+v)%10 = 13) :
    x = 4+9*v ∧ (x+1)/10 = v := by
  have hcases : v = 0 ∨ v = 1 := by omega
  rcases hcases with rfl | rfl
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩

private theorem five_four_six_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 6) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 12 ∧ p 2 = 2 := by
  have hcover := Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover
    p L ha (by omega) h0 (Or.inr (Or.inr (Or.inl h1)))
  rcases hcover with ⟨_hz,_hbound,_hhead,hng | hg⟩
  · rcases hng with ⟨hng,_hwidth,hp0,hl1,hh1,hl2,hcases⟩
    rcases hcases with ⟨_hp10,he⟩ | ⟨hp12,he⟩
    · omega
    · have hh2 : carry p (L-2) = 0 := by omega
      have hp2 := ng_one_zero_six _ _ _
        (ng_cell p L 2 1 0 6 ha (by omega) hng hl2 hh2 h2)
      exact ⟨hng,hp0,hp12,hp2⟩
  · rcases hg with ⟨hg,_hwidth,_hp0,_hl1,hcases⟩
    rcases hcases with ⟨_hpzero,_hl2,_hh1,he⟩ | ⟨hpnine,_hl2,_hhsame,he⟩
    · omega
    · have hh2 : carry p (L-2) = 0 := by omega
      have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
      change nextColumns p L 2 =
        (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
      rw [h2,hpnine,hh2] at he2
      omega

private theorem two_twelve_two_predecessor
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 2)
    (h1 : nextColumns p L 1 = 12)
    (h2 : nextColumns p L 2 = 2) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 1 := by
  have hcover := Direct196Nongrowth.TwoTenTwelveIncoming.two_ten_twelve_incoming_cover
    p L ha (by omega) h0 (Or.inr h1)
  rcases hcover with ⟨_hactual,_hfit,_hz,_hhead,hng | hg⟩
  · rcases hng with ⟨hng,_hwidth,hp0,_hl1,hl2,_hh1,hh2,hcases⟩
    rcases hcases with ⟨_hpfive,he⟩ | ⟨hpsix,_he⟩
    · omega
    · obtain ⟨hp2,_hl3,_hh3⟩ := ng_zero_zero _ 2 _ _
        (ng_cell p L 2 0 0 2 ha (by omega) hng hl2 hh2 h2)
      exact ⟨hng,hp0,hpsix,by simpa only [Nat.reduceDiv] using hp2⟩
  · rcases hg with ⟨_hg,_hwidth,_hp0,_hl1,_hbound,hcases⟩
    rcases hcases with ⟨_hp8,_hl2,_hh1,he⟩ | ⟨_hp17,_hl2,_hh1,he⟩ <;> omega

private theorem first_nongrowing_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 13) :
    p 0 = 5 ∧ p 1 = 4 ∧ p 2 = 6 := by
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0,hl1,hh1⟩ := ng_zero_zero _ 10 _ _
    (ng_cell p L 0 0 0 10 ha (by omega) hng hl0
      (by simpa only [Nat.sub_zero] using hng) h0)
  have hh10 : carry p (L-1) = 0 := by simpa only [Nat.reduceMod] using hh1
  obtain ⟨hp1,hl2,hh2⟩ := ng_zero_zero _ 8 _ _
    (ng_cell p L 1 0 0 8 ha (by omega) hng hl1 hh10 h1)
  have hh20 : carry p (L-2) = 0 := by simpa only [Nat.reduceMod] using hh2
  obtain ⟨hp2,_hl3,_hh3⟩ := ng_zero_zero _ 13 _ _
    (ng_cell p L 2 0 0 13 ha (by omega) hng hl2 hh20 h2)
  exact ⟨by simpa only [Nat.reduceDiv] using hp0,
    by simpa only [Nat.reduceDiv] using hp1,
    by simpa only [Nat.reduceDiv] using hp2⟩

private theorem actual_five_four_six_impossible
    (k W : Nat) (d : Nat → Nat)
    (hk : 2 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 6) : False := by
  obtain ⟨r,L,hr,har,hL,hwidthR,hcolsR⟩ :=
    previous_wide k W d (by omega) hcanon hW
  obtain ⟨hngR,hr0,hr1,hr2⟩ :=
    five_four_six_predecessor (columnSum r L) L har (by omega)
      ((hcolsR 0 (by omega)).trans h0)
      ((hcolsR 1 (by omega)).trans h1)
      ((hcolsR 2 (by omega)).trans h2)
  have hLW : L = W := by
    simpa only [nextWidth,if_pos hngR] using hwidthR
  subst L
  obtain ⟨q,M,hq,haq,hM,hwidthQ,hcolsQ⟩ :=
    previous_wide (k-1) W r (by omega) hr hW
  obtain ⟨hngQ,hq0,hq1,hq2⟩ :=
    two_twelve_two_predecessor (columnSum q M) M haq (by omega)
      ((hcolsQ 0 (by omega)).trans hr0)
      ((hcolsQ 1 (by omega)).trans hr1)
      ((hcolsQ 2 (by omega)).trans hr2)
  have hMW : M = W := by
    simpa only [nextWidth,if_pos hngQ] using hwidthQ
  subst M
  have htime : (k-1)-1 = k-2 := by omega
  rw [htime] at hq
  have htail :=
    P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
      (k-2) q W hq hq0
  have hpositive : 0 < columnSum q W 1 := by omega
  have hbound := (htail.2.2.2 hpositive).1
  rw [hq1,hq2] at hbound
  omega

private theorem first_growing_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 13) :
    ∃ b h : Nat, b ≤ 1 ∧ h ≤ 1 ∧
    p 0 = 9 ∧ p 1 = 18 ∧ p 2 = 4+9*b ∧
    carry p 0 = 0 ∧ carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = b ∧
    carry p (L-1) = 1 ∧ carry p (L-2) = b ∧ carry p (L-3) = h := by
  obtain ⟨hp0,hl1,hh1⟩ := growing_head_ten
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 10 ha hg h0)
  have hhigh := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hback := high_transition p L 1 ha (by omega)
  rw [hh1] at hback
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1,hh1] at he1
  simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he1
  obtain ⟨_ha0,hp1⟩ := growing_s_second (p 1) 0 (carry p (L-2))
    (ha.2.2.1 1 (by omega)) (by decide) hhigh hback
    (by simpa only [Nat.mul_zero,Nat.add_zero] using he1.symm)
  have hl2 : carry p 2 = 1 := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1,hl1] at ht
    exact ht
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  have hlast := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  obtain ⟨hp2,hdiv⟩ := second_growing_thirteen
    (p 2) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hhigh hlast
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hl2] at ht
    exact ht.trans hdiv
  exact ⟨carry p (L-2),carry p (L-3),hhigh,hlast,
    hp0,hp1,hp2,rfl,hl1,hl2,hl3,hh1,rfl,rfl⟩

private theorem second_incoming_profile
    (p : Nat → Nat) (L b : Nat) (ha : Admissible L p) (hL : 3 ≤ L)
    (_hb : b ≤ 1)
    (h0 : nextColumns p L 0 = 9)
    (h1 : nextColumns p L 1 = 18)
    (h2 : nextColumns p L 2 = 4+9*b) :
    b = 1 ∧ carry p L = 1 ∧
    ∃ v w : Nat, v ≤ 1 ∧ w ≤ 1 ∧
    p 0 = 18 ∧ p 1 = 18 ∧ p 2 = 4+9*v ∧
    carry p 0 = 0 ∧ carry p 1 = 1 ∧ carry p 2 = 1 ∧ carry p 3 = v ∧
    carry p (L-1) = 1 ∧ carry p (L-2) = v ∧ carry p (L-3) = w := by
  have hl0 : carry p 0 = 0 := rfl
  have hg : carry p L = 1 := by
    have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    by_cases hng : carry p L = 0
    · obtain ⟨_hp0,hl1,hh1⟩ := ng_0_0_9 _ _ _
        (ng_cell p L 0 0 0 9 ha (by omega) hng hl0
          (by simpa only [Nat.sub_zero] using hng) h0)
      exact False.elim (ng_0_1_eighteen_impossible _ _ _
        (ng_cell p L 1 0 1 18 ha (by omega) hng hl1 hh1 h1))
    · omega
  obtain ⟨hp0,hl1⟩ := growing_head_nine
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 9 ha hg h0)
  have hh1bit := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hv := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hw := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  obtain ⟨hp1,hh1⟩ := growing_eighteen_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hh1bit hv
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = 1 := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1,hl1] at ht
    exact ht
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  have hb1 : b = 1 := by
    have hvCases : carry p (L-2) = 0 ∨ carry p (L-2) = 1 := by omega
    rcases hvCases with hv0 | hv1
    · rw [hv0] at he2
      omega
    · rw [hv1] at he2
      omega
  rw [hb1] at he2
  have he13 : (p 2+1)%10+(18+carry p (L-2))%10 = 13 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using he2.symm
  obtain ⟨hp2,hdiv⟩ := second_growing_thirteen
    (p 2) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hv hw
    (high_transition p L 2 ha (by omega)) he13
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hl2] at ht
    exact ht.trans hdiv
  exact ⟨hb1,hg,carry p (L-2),carry p (L-3),hv,hw,
    hp0,hp1,hp2,hl0,hl1,hl2,hl3,hh1,rfl,rfl⟩

theorem actual196_ten_eight_thirteen_two_growing_predecessors
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 10)
    (h1 : columnSum d W 1 = 8)
    (h2 : columnSum d W 2 = 13) :
    7 ≤ W ∧
    ∃ r : Nat → Nat, ∃ L : Nat, ∃ q : Nat → Nat, ∃ M h v w : Nat,
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧ 6 ≤ L ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i) ∧
      carry (columnSum r L) L = 1 ∧ L+1 = W ∧ h ≤ 1 ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [9,18,13] ∧
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
        carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,0,1,1] ∧
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
        carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,1,1,h] ∧
      (L = 6 → h = 1) ∧
      Canonical (orbit 196 (k-2)) q M ∧
      Admissible M (columnSum q M) ∧ 5 ≤ M ∧
      nextWidth (columnSum q M) M = L ∧
      (∀ i : Nat, i < L → nextColumns (columnSum q M) M i = columnSum r L i) ∧
      carry (columnSum q M) M = 1 ∧ M+1 = L ∧ v ≤ 1 ∧ w ≤ 1 ∧
      [columnSum q M 0,columnSum q M 1,columnSum q M 2] = [18,18,4+9*v] ∧
      [carry (columnSum q M) 0,carry (columnSum q M) 1,
        carry (columnSum q M) 2,carry (columnSum q M) 3] = [0,1,1,v] ∧
      [carry (columnSum q M) M,carry (columnSum q M) (M-1),
        carry (columnSum q M) (M-2),carry (columnSum q M) (M-3)] = [1,1,v,w] ∧
      (M = 5 → v = 0 ∧ w = 1) ∧ (M = 6 → w = v) := by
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
  have he0 := (hcolsR 0 (by omega)).trans h0
  have he1 := (hcolsR 1 (by omega)).trans h1
  have he2 := (hcolsR 2 (by omega)).trans h2
  have hgR : carry (columnSum r L) L = 1 := by
    have hbit := carry_bounded (columnSum r L) L har.2.2.1 L (Nat.le_refl L)
    by_cases hng : carry (columnSum r L) L = 0
    · obtain ⟨hr0,hr1,hr2⟩ :=
        first_nongrowing_profile (columnSum r L) L har (by omega) hng he0 he1 he2
      have hLW : L = W := by
        simpa only [nextWidth,if_pos hng] using hwidthR
      exact False.elim (actual_five_four_six_impossible
        (k-1) L r (by omega) hr (by omega) hr0 hr1 hr2)
    · omega
  obtain ⟨b,h,hb,hh,hr0,hr1,hr2,rl0,rl1,rl2,rl3,rh1,rh2,rh3⟩ :=
    first_growing_profile (columnSum r L) L har (by omega) hgR he0 he1 he2
  have hLW : L+1 = W := by
    have hnonzero : carry (columnSum r L) L ≠ 0 := by omega
    simpa only [nextWidth,if_neg hnonzero] using hwidthR
  have hL5 : 5 ≤ L := by
    by_cases hfour : L = 4
    · have hs := columnSum_symmetric r L 1 (by omega)
      have hi : L-1-1 = 2 := by omega
      rw [hi,hr1,hr2] at hs
      omega
    · omega
  obtain ⟨q,M,hq,haq,hM,hwidthQ,hcolsQ⟩ :=
    previous_wide (k-1) L r (by omega) hr hL5
  have htime : (k-1)-1 = k-2 := by omega
  rw [htime] at hq
  obtain ⟨hb1,hgQ,v,w,hv,hw,hq0,hq1,hq2,ql0,ql1,ql2,ql3,qh1,qh2,qh3⟩ :=
    second_incoming_profile (columnSum q M) M b haq (by omega) hb
      ((hcolsQ 0 (by omega)).trans hr0)
      ((hcolsQ 1 (by omega)).trans hr1)
      ((hcolsQ 2 (by omega)).trans hr2)
  rw [hb1] at hr2 rl3 rh2
  have hr213 : columnSum r L 2 = 13 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using hr2
  have hL6 : 6 ≤ L := by
    by_cases hfive : L = 5
    · have hc := odd_center_input r 2
      have hi : 2*2+1 = L := by omega
      rw [hi,hr213] at hc
      omega
    · omega
  have hML : M+1 = L := by
    have hnonzero : carry (columnSum q M) M ≠ 0 := by omega
    simpa only [nextWidth,if_neg hnonzero] using hwidthQ
  have hM5 : 5 ≤ M := by omega
  have hW7 : 7 ≤ W := by omega
  have hr6 : L = 6 → h = 1 := by
    intro hsix
    have hi : L-3 = 3 := by omega
    have hsame : carry (columnSum r L) (L-3) = 1 := by simpa only [hi] using rl3
    exact rh3.symm.trans hsame
  have hq5 : M = 5 → v = 0 ∧ w = 1 := by
    intro hfive
    have hc := odd_center_input q 2
    have hi : 2*2+1 = M := by omega
    rw [hi,hq2] at hc
    have hv0 : v = 0 := by omega
    have hind : M-3 = 2 := by omega
    have hsame : carry (columnSum q M) (M-3) = 1 := by simpa only [hind] using ql2
    exact ⟨hv0,qh3.symm.trans hsame⟩
  have hq6 : M = 6 → w = v := by
    intro hsix
    have hind : M-3 = 3 := by omega
    have hsame : carry (columnSum q M) (M-3) = v := by simpa only [hind] using ql3
    exact qh3.symm.trans hsame
  refine ⟨hW7,r,L,q,M,h,v,w,hr,har,hL6,hwidthR,hcolsR,hgR,hLW,hh,
    ?_,?_,?_,hr6,hq,haq,hM5,hwidthQ,hcolsQ,hgQ,hML,hv,hw,?_,?_,?_,hq5,hq6⟩
  · simp only [hr0,hr1,hr213]
  · simp only [rl0,rl1,rl2,rl3]
  · simp only [hgR,rh1,rh2,rh3]
  · simp only [hq0,hq1,hq2]
  · simp only [ql0,ql1,ql2,ql3]
  · simp only [hgQ,qh1,qh2,qh3]

#print axioms P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile.actual196_ten_eight_thirteen_two_growing_predecessors
end P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile
