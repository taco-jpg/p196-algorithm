import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.TenThirteenSixZeroPrefixImageObstruction

namespace P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.TenThirteenSixZeroPrefixImageObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! A four-predecessor exclusion for the SAME original196 row.
The exact low/high cuts are retained through every inverse transition.
The earlier two-endpoint module is imported unchanged. -/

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

private theorem ng_0_0_10
    (x a b : Nat) (h : NgCell x 0 0 10 a b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_13
    (x a b : Nat) (h : NgCell x 0 0 13 a b) :
    x = 6 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_15
    (x a b : Nat) (h : NgCell x 0 1 15 a b) :
    x = 17 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_1_0
    (x a b : Nat) (h : NgCell x 1 1 0 a b) :
    x = 9 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_1_9
    (x a b : Nat) (h : NgCell x 1 1 9 a b) :
    x = 14 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_5
    (x a b : Nat) (h : NgCell x 0 0 5 a b) :
    x = 2 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_6
    (x a b : Nat) (h : NgCell x 0 1 6 a b) :
    x = 13 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_0_17
    (x a b : Nat) (h : NgCell x 1 0 17 a b) :
    x = 8 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_9
    (x a b : Nat) (h : NgCell x 0 0 9 a b) :
    x = 4 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_14
    (x a b : Nat) (h : NgCell x 0 0 14 a b) :
    x = 7 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_2
    (x a b : Nat) (h : NgCell x 0 0 2 a b) :
    x = 1 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_8
    (x a b : Nat) (h : NgCell x 0 1 8 a b) :
    x = 14 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_0_4
    (x a b : Nat) (h : NgCell x 1 0 4 a b) :
    x = 1 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_0_7
    (x a b : Nat) (h : NgCell x 1 0 7 a b) :
    x = 3 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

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

private theorem growing_head_ten (x a b : Nat) (h : GrowingHead x a b 10) :
    x = 9 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_head_five (x a b : Nat) (h : GrowingHead x a b 5) :
    x = 14 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_head_two (x a b : Nat) (h : GrowingHead x a b 2) :
    x = 11 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_head_one (x a b : Nat) (h : GrowingHead x a b 1) :
    x = 10 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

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

private theorem ng_outer_one_impossible
    (x a b : Nat) (_hxpos : 0 < x) (h : NgCell x 0 0 1 a b) : False := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem five_six_second_scalar
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (14+b)%10 = 6) :
    x = 1 ∨ x = 10 := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 4 = 6 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 4 = 6 at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 5 = 6 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 5 = 6 at _hout
    omega

private theorem one_six_second_scalar
    (x a b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hlow : a = (x+1)/10) (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (10+b)%10 = 6) :
    (x = 5 ∧ a = 0) ∨ (x = 14 ∧ a = 1) := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 0 = 6 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 0 = 6 at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 1 = 6 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 1 = 6 at _hout
    omega

private theorem five_fourteen_third_scalar
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : x%10 + (5+b)%10 = 14) :
    (x = 9 ∧ c = 0) ∨ x = 18 := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change x%10 + 5 = 14 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change x%10 + 5 = 14 at _hout
    omega
  · change 1 = x/10 at _hback
    change x%10 + 6 = 14 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change x%10 + 6 = 14 at _hout
    omega

private theorem fourteen_fourteen_third_scalar
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (14+b)%10 = 14) :
    x = 18 := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 4 = 14 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 4 = 14 at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 5 = 14 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 5 = 14 at _hout
    omega

private theorem growing_ten_thirteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 10) (h1 : nextColumns p L 1 = 13) : False := by
  obtain ⟨hp0, hc1, hh1⟩ := growing_head_ten
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 10 ha hg h0)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he
  rw [h1, hp0, hc1, hh1] at he
  have hm := Nat.mod_lt (p 1 + 0) (by decide : 0 < 10)
  omega

private theorem growing_two_thirteen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 13) : False := by
  obtain ⟨hp0, hc1⟩ := growing_head_two
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 2 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he
  rw [h1, hp0, hc1] at he
  have hm := Nat.mod_lt (p 1 + 1) (by decide : 0 < 10)
  omega

private theorem growing_five_six_seventeen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 17) : False := by
  obtain ⟨hp0, hc1⟩ := growing_head_five
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 5 ha hg h0)
  have hb1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hb2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have ht1 := high_transition p L 1 ha (by omega)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hc1] at he1
  have hp1cases := five_six_second_scalar
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb1 hb2 ht1 he1.symm
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2] at he2
  have hm := Nat.mod_lt (p 2 + carry p 2) (by decide : 0 < 10)
  rcases hp1cases with hp1 | hp1
  · rw [hp1] at he2
    omega
  · rw [hp1] at he2
    omega

private theorem eighteen_delay_lower (b : Nat) (_hb : b ≤ 1) :
    8 ≤ (18+b)%10 := by
  omega

private theorem one_six_fourteen_small_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 14) (h3 : nextColumns p L 3 ≤ 3) : False := by
  by_cases hng : carry p L = 0
  · have hhigh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
    exact ng_outer_one_impossible (p 0) (carry p 1) (carry p (L-1)) ha.2.1
      (ng_cell p L 0 0 0 1 ha ha.1 hng rfl hhigh0 h0)
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    obtain ⟨hp0, hc1⟩ := growing_head_one
      (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 1 ha hg h0)
    have hb1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
    have hb2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
    have hb3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
    have ht1 := high_transition p L 1 ha (by omega)
    have ht2 := high_transition p L 2 ha (by omega)
    have hl2 := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hc1] at hl2
    have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
    change nextColumns p L 1 =
      (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
    rw [h1, hp0, hc1] at he1
    have hp1cases := one_six_second_scalar
      (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2))
      (ha.2.2.1 1 (by omega)) hb1 hb2 hl2 ht1 he1.symm
    have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
    change nextColumns p L 2 =
      (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
    rw [h2] at he2
    have hthird : (p 2 = 9 ∧ carry p (L-3) = 0) ∨ p 2 = 18 := by
      rcases hp1cases with ⟨hp1, hc2⟩ | ⟨hp1, hc2⟩
      · have hout : (p 2)%10 + (5 + carry p (L-2))%10 = 14 := by
          simpa only [hp1, hc2, Nat.add_zero] using he2.symm
        exact five_fourteen_third_scalar
          (p 2) (carry p (L-2)) (carry p (L-3))
          (ha.2.2.1 2 (by omega)) hb2 hb3 ht2 hout
      · have hout : (p 2 + 1)%10 + (14 + carry p (L-2))%10 = 14 := by
          simpa only [hp1, hc2] using he2.symm
        exact Or.inr (fourteen_fourteen_third_scalar
          (p 2) (carry p (L-2)) (carry p (L-3))
          (ha.2.2.1 2 (by omega)) hb2 hb3 ht2 hout)
    have hdelay : 8 ≤ (p 2 + carry p (L-3))%10 := by
      rcases hthird with ⟨hp2, hh3⟩ | hp2
      · simpa only [hp2, hh3] using (show 8 ≤ 9 by decide)
      · simpa only [hp2] using eighteen_delay_lower (carry p (L-3)) hb3
    have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
    change nextColumns p L 3 =
      (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
    omega

private theorem pull_ten_thirteen_fifteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 15)
    (h3 : nextColumns p L 3 = 0 ∨ nextColumns p L 3 = 9) :
    carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 6 ∧ p 2 = 17 ∧
      (p 3 = 9 ∨ p 3 = 14) := by
  have hng : carry p L = 0 := by
    by_cases h : carry p L = 0
    · exact h
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact False.elim (growing_ten_thirteen_impossible p L ha hL hg h0 h1)
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_10
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 10 ha (by omega) hng
      rfl hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_0_13
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 0 13 ha (by omega) hng
      hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_0_1_15
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 0 1 15 ha (by omega) hng
      hl2 hh2 h2)
  refine ⟨hng, hp0, hp1, hp2, ?_⟩
  rcases h3 with h3 | h3
  · left
    exact (ng_1_1_0
      (p 3) (carry p 4) (carry p (L-4))
      (ng_cell p L 3 1 1 0 ha (by omega) hng hl3 hh3 h3)).1
  · right
    exact (ng_1_1_9
      (p 3) (carry p 4) (carry p (L-4))
      (ng_cell p L 3 1 1 9 ha (by omega) hng hl3 hh3 h3)).1

private theorem pull_five_six_seventeen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 5)
    (h1 : nextColumns p L 1 = 6)
    (h2 : nextColumns p L 2 = 17)
    (h3 : nextColumns p L 3 = 9 ∨ nextColumns p L 3 = 14) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 8 ∧
      (p 3 = 4 ∨ p 3 = 7) := by
  have hng : carry p L = 0 := by
    by_cases h : carry p L = 0
    · exact h
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact False.elim (growing_five_six_seventeen_impossible p L ha hL hg h0 h1 h2)
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_5
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 5 ha (by omega) hng
      rfl hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_1_6
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 1 6 ha (by omega) hng
      hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_1_0_17
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 1 0 17 ha (by omega) hng
      hl2 hh2 h2)
  refine ⟨hng, hp0, hp1, hp2, ?_⟩
  rcases h3 with h3 | h3
  · left
    exact (ng_0_0_9
      (p 3) (carry p 4) (carry p (L-4))
      (ng_cell p L 3 0 0 9 ha (by omega) hng hl3 hh3 h3)).1
  · right
    exact (ng_0_0_14
      (p 3) (carry p 4) (carry p (L-4))
      (ng_cell p L 3 0 0 14 ha (by omega) hng hl3 hh3 h3)).1

private theorem pull_two_thirteen_eight
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2)
    (h1 : nextColumns p L 1 = 13)
    (h2 : nextColumns p L 2 = 8)
    (h3 : nextColumns p L 3 = 4 ∨ nextColumns p L 3 = 7) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 14 ∧
      (p 3 = 1 ∨ p 3 = 3) := by
  have hng : carry p L = 0 := by
    by_cases h : carry p L = 0
    · exact h
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact False.elim (growing_two_thirteen_impossible p L ha hL hg h0 h1)
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_2
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 2 ha (by omega) hng
      rfl hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_0_13
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 0 13 ha (by omega) hng
      hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_0_1_8
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 0 1 8 ha (by omega) hng
      hl2 hh2 h2)
  refine ⟨hng, hp0, hp1, hp2, ?_⟩
  rcases h3 with h3 | h3
  · left
    exact (ng_1_0_4
      (p 3) (carry p 4) (carry p (L-4))
      (ng_cell p L 3 1 0 4 ha (by omega) hng hl3 hh3 h3)).1
  · right
    exact (ng_1_0_7
      (p 3) (carry p 4) (carry p (L-4))
      (ng_cell p L 3 1 0 7 ha (by omega) hng hl3 hh3 h3)).1

private theorem same_canonical_columns
    (n : Nat) (d e : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (he : Canonical n e L) :
    ∀ i : Nat, i < L → columnSum d L i = columnSum e L i := by
  have heq := value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  intro i hi
  have hm : L - 1 - i < L := by omega
  simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]


private theorem actual_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      ∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨a, L, hprev⟩ := canonical_exists (orbit 196 k)
      (DecimalDigits.orbit_positive 196 (by decide) k)
    have ha : Admissible L (columnSum a L) :=
      NormalizationBridge.canonical_admissible (orbit 196 k) a L hprev
    obtain ⟨f, hf, hcols⟩ :=
      representation_next (orbit 196 k) a (columnSum a L) L hprev (fun _ _ => rfl)
    have hcur : Canonical (step (orbit 196 k)) d W := hc
    have hwidth : W = nextWidth (columnSum a L) L :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) d W hcur).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 k)) f (nextWidth (columnSum a L) L) hf)
    have hmax : nextWidth (columnSum a L) L ≤ L+1 := by
      unfold nextWidth
      split <;> omega
    have hL : 4 ≤ L := by omega
    subst W
    refine ⟨a, L, hprev, ha, hL, rfl, ?_⟩
    intro i hi
    have heq := same_canonical_columns (step (orbit 196 k)) d f
      (nextWidth (columnSum a L) L) hcur hf i hi
    exact (hcols i hi).symm.trans heq.symm

/-- Four actual predecessors exclude the two prefixes [10,13,15,0]
and [10,13,15,9] on the supplied original196 canonical row. -/
theorem actual196_row_cannot_have_ten_thirteen_fifteen_zero_or_nine_prefix
    (k W : Nat) (d : Nat → Nat)
    (hk : 4 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 15)
    (h3 : columnSum d W 3 = 0 ∨ columnSum d W 3 = 9) : False := by
  obtain ⟨a, L, hca, haa, hL, hwa, hea⟩ :=
    actual_predecessor k W d (by omega) hc hW
  have ha3 : nextColumns (columnSum a L) L 3 = 0 ∨
      nextColumns (columnSum a L) L 3 = 9 := by
    simpa only [hea 3 (by omega)] using h3
  obtain ⟨hnga, ha0, ha1, ha2, ha3⟩ := pull_ten_thirteen_fifteen
    (columnSum a L) L haa hL
    ((hea 0 (by omega)).trans h0) ((hea 1 (by omega)).trans h1)
    ((hea 2 (by omega)).trans h2) ha3
  have hLW : L = W := by simpa only [nextWidth, hnga, if_true] using hwa
  subst L

  obtain ⟨b, M, hcb, hab, hM, hwb, heb⟩ :=
    actual_predecessor (k-1) W a (by omega) hca hW
  have hb3 : nextColumns (columnSum b M) M 3 = 9 ∨
      nextColumns (columnSum b M) M 3 = 14 := by
    simpa only [heb 3 (by omega)] using ha3
  obtain ⟨hngb, hb0, hb1, hb2, hb3⟩ := pull_five_six_seventeen
    (columnSum b M) M hab hM
    ((heb 0 (by omega)).trans ha0) ((heb 1 (by omega)).trans ha1)
    ((heb 2 (by omega)).trans ha2) hb3
  have hMW : M = W := by simpa only [nextWidth, hngb, if_true] using hwb
  subst M
  have hcb' : Canonical (orbit 196 (k-2)) b W := by
    simpa only [show (k-1)-1 = k-2 by omega] using hcb

  obtain ⟨c, N, hcc, hac, hN, hwc, hec⟩ :=
    actual_predecessor (k-2) W b (by omega) hcb' hW
  have hc3 : nextColumns (columnSum c N) N 3 = 4 ∨
      nextColumns (columnSum c N) N 3 = 7 := by
    simpa only [hec 3 (by omega)] using hb3
  obtain ⟨hngc, hc0, hc1, hc2, hc3⟩ := pull_two_thirteen_eight
    (columnSum c N) N hac hN
    ((hec 0 (by omega)).trans hb0) ((hec 1 (by omega)).trans hb1)
    ((hec 2 (by omega)).trans hb2) hc3
  have hNW : N = W := by simpa only [nextWidth, hngc, if_true] using hwc
  subst N
  have hcc' : Canonical (orbit 196 (k-3)) c W := by
    simpa only [show (k-2)-1 = k-3 by omega] using hcc

  obtain ⟨e, A, _hce, hae, hA, _hwe, hee⟩ :=
    actual_predecessor (k-3) W c (by omega) hcc' hW
  have hsmall : columnSum c W 3 ≤ 3 := by
    rcases hc3 with hc3 | hc3 <;> omega
  have he3 : nextColumns (columnSum e A) A 3 ≤ 3 := by
    rw [hee 3 (by omega)]
    exact hsmall
  exact one_six_fourteen_small_impossible (columnSum e A) A hae hA
    ((hee 0 (by omega)).trans hc0) ((hee 1 (by omega)).trans hc1)
    ((hee 2 (by omega)).trans hc2) he3

/-- In the retained affine parent profile, every u=1 arm is excluded
using the SAME original196 row and its four actual predecessors. -/
theorem actual196_affine_parent_first_bit_zero
    (k W u v w : Nat) (d : Nat → Nat)
    (hk : 4 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hwv : w ≤ v)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4 + 9*u)
    (h2 : columnSum d W 2 = 6 + 9*v)
    (h3 : columnSum d W 3 = 9*w) : u = 0 := by
  have huv := actual196_affine_parent_bits_order
    k W u v w d (by omega) hc hW hu hv hw hwv h0 h1 h2 h3
  by_cases hu0 : u = 0
  · exact hu0
  · have hu1 : u = 1 := by omega
    have hv1 : v = 1 := by omega
    have hwcases : w = 0 ∨ w = 1 := by omega
    have h13 : columnSum d W 1 = 13 := by simpa only [hu1] using h1
    have h15 : columnSum d W 2 = 15 := by simpa only [hv1] using h2
    have htail : columnSum d W 3 = 0 ∨ columnSum d W 3 = 9 := by
      rcases hwcases with hw0 | hw1
      · left
        simpa only [hw0] using h3
      · right
        simpa only [hw1] using h3
    exact False.elim
      (actual196_row_cannot_have_ten_thirteen_fifteen_zero_or_nine_prefix
        k W d hk hc hW h0 h13 h15 htail)

#print axioms P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero.actual196_row_cannot_have_ten_thirteen_fifteen_zero_or_nine_prefix
#print axioms P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero.actual196_affine_parent_first_bit_zero

end P196.Actual196NongrowthAdjacency.TenThirteenFifteenParentBitZero
