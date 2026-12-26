import P196Research82.Source35RetainedA17OrderedBits

/-!
SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW.
Both w=0 and w=1 are retained in the three exact nongrowing profiles.
Four genuine predecessor edges exclude [10,13,15,9*w] for w<=1.
The same retained donor is returned with its prior ordered-bit result,
then u=0. The old ordered-bit source has a separate completed source review.
No Source35 B1/e13 or sixth-column argument is reproved here.
The remaining w=1 and original branch selections are not inferred.
-/
namespace P196Research82.Source35RetainedA17FirstBitZero

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open DecimalWidthGrowth NormalizationBridge
open P196Research82.Source35OriginalRowIdentification

set_option autoImplicit false
set_option Elab.async false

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

private theorem growing_five_six_large_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 6)
    (h2 : 12 ≤ nextColumns p L 2) : False := by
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
  have hm := Nat.mod_lt (p 2 + carry p 2) (by decide : 0 < 10)
  rcases hp1cases with hp1 | hp1
  · rw [hp1] at he2
    omega
  · rw [hp1] at he2
    omega

private theorem four_prefix_congr
    (q r : Nat → Nat) (W : Nat) (hW : 4≤W)
    (h : ∀ i, i<W → q i=r i) :
    wordPrefix q 4=wordPrefix r 4 := by
  change [q 0,q 1,q 2,q 3]=[r 0,r 1,r 2,r 3]
  rw [h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega)]

private theorem ng_1_1_nine_bit
    (x a b w : Nat) (hw : w≤1) (h : NgCell x 1 1 (9*w) a b) :
    x=9+5*w ∧ a=1 ∧ b=1-w := by
  have hwCases : w=0 ∨ w=1 := by omega
  rcases hwCases with rfl | rfl <;>
    rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩ <;> omega

private theorem ng_0_0_nine_plus_five_bit
    (x a b w : Nat) (hw : w≤1) (h : NgCell x 0 0 (9+5*w) a b) :
    x=4+3*w ∧ a=0 ∧ b=1-w := by
  have hwCases : w=0 ∨ w=1 := by omega
  rcases hwCases with rfl | rfl <;>
    rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩ <;> omega

private theorem ng_1_0_four_plus_three_bit
    (x a b w : Nat) (hw : w≤1) (h : NgCell x 1 0 (4+3*w) a b) :
    x=1+2*w ∧ a=0 ∧ b=1-w := by
  have hwCases : w=0 ∨ w=1 := by omega
  rcases hwCases with rfl | rfl <;>
    rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩ <;> omega

theorem incoming_ten_thirteen_fifteen_nine_bit
    (p : Nat → Nat) (K w : Nat) (ha : Admissible K p)
    (hK : 4 ≤ K) (hw : w≤1)
    (hp : wordPrefix (nextColumns p K) 4 = [10,13,15,9*w]) :
    carry p K=0 ∧ wordPrefix p 4=[5,6,17,9+5*w] ∧
    wordPrefix (carry p) 5=[0,0,0,1,1] ∧
    wordPrefix (fun i => carry p (K-i)) 5=[0,0,1,1,1-w] := by
  have hList : [nextColumns p K 0,nextColumns p K 1,
    nextColumns p K 2,nextColumns p K 3]=[10,13,15,9*w] := hp
  have h0 := (List.cons.inj hList).1
  have h1 := (List.cons.inj (List.cons.inj hList).2).1
  have h2 := (List.cons.inj (List.cons.inj (List.cons.inj hList).2).2).1
  have h3 := (List.cons.inj (List.cons.inj
    (List.cons.inj (List.cons.inj hList).2).2).2).1
  have hng : carry p K=0 := by
    by_cases h : carry p K=0
    · exact h
    · have hb := carry_bounded p K ha.2.2.1 K (Nat.le_refl K)
      have hg : carry p K=1 := by omega
      exact False.elim (growing_ten_thirteen_impossible p K ha hK hg h0 h1)
  have hh0 : carry p (K-0)=0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_10
    (p 0) (carry p 1) (carry p (K-1))
    (ng_cell p K 0 0 0 (10) ha (by omega) hng
      rfl hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_0_0_13
    (p 1) (carry p 2) (carry p (K-2))
    (ng_cell p K 1 0 0 (13) ha (by omega) hng
      hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_0_1_15
    (p 2) (carry p 3) (carry p (K-3))
    (ng_cell p K 2 0 1 (15) ha (by omega) hng
      hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_1_1_nine_bit
    (p 3) (carry p 4) (carry p (K-4)) w hw
    (ng_cell p K 3 1 1 (9*w) ha (by omega) hng
      hl3 hh3 h3)
  refine ⟨hng,?_,?_,?_⟩
  · change [p 0,p 1,p 2,p 3]=[5,6,17,9+5*w]
    rw [hp0,hp1,hp2,hp3]
  · change [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4]=[0,0,0,1,1]
    rw [show carry p 0=0 from rfl,hl1,hl2,hl3,hl4]
  · change [carry p (K-0),carry p (K-1),carry p (K-2),
      carry p (K-3),carry p (K-4)]=[0,0,1,1,1-w]
    rw [hh0,hh1,hh2,hh3,hh4]

theorem incoming_five_six_seventeen_nine_bit
    (p : Nat → Nat) (K w : Nat) (ha : Admissible K p)
    (hK : 4 ≤ K) (hw : w≤1)
    (hp : wordPrefix (nextColumns p K) 4 = [5,6,17,9+5*w]) :
    carry p K=0 ∧ wordPrefix p 4=[2,13,8,4+3*w] ∧
    wordPrefix (carry p) 5=[0,0,1,0,0] ∧
    wordPrefix (fun i => carry p (K-i)) 5=[0,1,0,0,1-w] := by
  have hList : [nextColumns p K 0,nextColumns p K 1,
    nextColumns p K 2,nextColumns p K 3]=[5,6,17,9+5*w] := hp
  have h0 := (List.cons.inj hList).1
  have h1 := (List.cons.inj (List.cons.inj hList).2).1
  have h2 := (List.cons.inj (List.cons.inj (List.cons.inj hList).2).2).1
  have h3 := (List.cons.inj (List.cons.inj
    (List.cons.inj (List.cons.inj hList).2).2).2).1
  have hng : carry p K=0 := by
    by_cases h : carry p K=0
    · exact h
    · have hb := carry_bounded p K ha.2.2.1 K (Nat.le_refl K)
      have hg : carry p K=1 := by omega
      exact False.elim (growing_five_six_large_impossible p K ha hK hg h0 h1 (by rw [h2]; decide))
  have hh0 : carry p (K-0)=0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_5
    (p 0) (carry p 1) (carry p (K-1))
    (ng_cell p K 0 0 0 (5) ha (by omega) hng
      rfl hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_0_1_6
    (p 1) (carry p 2) (carry p (K-2))
    (ng_cell p K 1 0 1 (6) ha (by omega) hng
      hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_1_0_17
    (p 2) (carry p 3) (carry p (K-3))
    (ng_cell p K 2 1 0 (17) ha (by omega) hng
      hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_0_0_nine_plus_five_bit
    (p 3) (carry p 4) (carry p (K-4)) w hw
    (ng_cell p K 3 0 0 (9+5*w) ha (by omega) hng
      hl3 hh3 h3)
  refine ⟨hng,?_,?_,?_⟩
  · change [p 0,p 1,p 2,p 3]=[2,13,8,4+3*w]
    rw [hp0,hp1,hp2,hp3]
  · change [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4]=[0,0,1,0,0]
    rw [show carry p 0=0 from rfl,hl1,hl2,hl3,hl4]
  · change [carry p (K-0),carry p (K-1),carry p (K-2),
      carry p (K-3),carry p (K-4)]=[0,1,0,0,1-w]
    rw [hh0,hh1,hh2,hh3,hh4]

theorem incoming_two_thirteen_eight_four_bit
    (p : Nat → Nat) (K w : Nat) (ha : Admissible K p)
    (hK : 4 ≤ K) (hw : w≤1)
    (hp : wordPrefix (nextColumns p K) 4 = [2,13,8,4+3*w]) :
    carry p K=0 ∧ wordPrefix p 4=[1,6,14,1+2*w] ∧
    wordPrefix (carry p) 5=[0,0,0,1,0] ∧
    wordPrefix (fun i => carry p (K-i)) 5=[0,0,1,0,1-w] := by
  have hList : [nextColumns p K 0,nextColumns p K 1,
    nextColumns p K 2,nextColumns p K 3]=[2,13,8,4+3*w] := hp
  have h0 := (List.cons.inj hList).1
  have h1 := (List.cons.inj (List.cons.inj hList).2).1
  have h2 := (List.cons.inj (List.cons.inj (List.cons.inj hList).2).2).1
  have h3 := (List.cons.inj (List.cons.inj
    (List.cons.inj (List.cons.inj hList).2).2).2).1
  have hng : carry p K=0 := by
    by_cases h : carry p K=0
    · exact h
    · have hb := carry_bounded p K ha.2.2.1 K (Nat.le_refl K)
      have hg : carry p K=1 := by omega
      exact False.elim (growing_two_thirteen_impossible p K ha hK hg h0 h1)
  have hh0 : carry p (K-0)=0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_0_0_2
    (p 0) (carry p 1) (carry p (K-1))
    (ng_cell p K 0 0 0 (2) ha (by omega) hng
      rfl hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_0_0_13
    (p 1) (carry p 2) (carry p (K-2))
    (ng_cell p K 1 0 0 (13) ha (by omega) hng
      hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_0_1_8
    (p 2) (carry p 3) (carry p (K-3))
    (ng_cell p K 2 0 1 (8) ha (by omega) hng
      hl2 hh2 h2)
  obtain ⟨hp3,hl4,hh4⟩ := ng_1_0_four_plus_three_bit
    (p 3) (carry p 4) (carry p (K-4)) w hw
    (ng_cell p K 3 1 0 (4+3*w) ha (by omega) hng
      hl3 hh3 h3)
  refine ⟨hng,?_,?_,?_⟩
  · change [p 0,p 1,p 2,p 3]=[1,6,14,1+2*w]
    rw [hp0,hp1,hp2,hp3]
  · change [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4]=[0,0,0,1,0]
    rw [show carry p 0=0 from rfl,hl1,hl2,hl3,hl4]
  · change [carry p (K-0),carry p (K-1),carry p (K-2),
      carry p (K-3),carry p (K-4)]=[0,0,1,0,1-w]
    rw [hh0,hh1,hh2,hh3,hh4]

theorem actual_ten_thirteen_fifteen_nine_bit_false
    (s W w : Nat) (r : Nat → Nat) (hs : 4 ≤ s) (hW : 5 ≤ W)
    (hr : Canonical (orbit 196 s) r W) (hw : w≤1)
    (hp : wordPrefix (columnSum r W) 4=[10,13,15,9*w]) : False := by
  obtain ⟨a,A,ha,hAd,hA,hAW,hAr⟩ :=
    actual_predecessor s W r (by omega) hr hW
  have haNext : wordPrefix (nextColumns (columnSum a A) A) 4=[10,13,15,9*w] :=
    (four_prefix_congr _ _ W (by omega) hAr).trans hp
  obtain ⟨haNG,haHead,_haLow,_haHigh⟩ :=
    incoming_ten_thirteen_fifteen_nine_bit (columnSum a A) A w hAd hA hw haNext
  have hSameA : A=W := by simpa only [nextWidth,haNG,if_true] using hAW
  subst A
  obtain ⟨b,B,hb,hBd,hB,hBW,hBa⟩ :=
    actual_predecessor (s-1) W a (by omega) ha hW
  have hbNext : wordPrefix (nextColumns (columnSum b B) B) 4=[5,6,17,9+5*w] :=
    (four_prefix_congr _ _ W (by omega) hBa).trans haHead
  obtain ⟨hbNG,hbHead,_hbLow,_hbHigh⟩ :=
    incoming_five_six_seventeen_nine_bit (columnSum b B) B w hBd hB hw hbNext
  have hSameB : B=W := by simpa only [nextWidth,hbNG,if_true] using hBW
  subst B
  have hbTime : Canonical (orbit 196 (s-2)) b W := by
    simpa only [show (s-1)-1=s-2 by omega] using hb
  obtain ⟨c,C,hc,hCd,hC,hCW,hCb⟩ :=
    actual_predecessor (s-2) W b (by omega) hbTime hW
  have hcNext : wordPrefix (nextColumns (columnSum c C) C) 4=[2,13,8,4+3*w] :=
    (four_prefix_congr _ _ W (by omega) hCb).trans hbHead
  obtain ⟨hcNG,hcHead,_hcLow,_hcHigh⟩ :=
    incoming_two_thirteen_eight_four_bit (columnSum c C) C w hCd hC hw hcNext
  have hSameC : C=W := by simpa only [nextWidth,hcNG,if_true] using hCW
  subst C
  have hcTime : Canonical (orbit 196 (s-3)) c W := by
    simpa only [show (s-2)-1=s-3 by omega] using hc
  obtain ⟨d,D,_hd,hDd,hD,_hDW,hDc⟩ :=
    actual_predecessor (s-3) W c (by omega) hcTime hW
  have hdNext : wordPrefix (nextColumns (columnSum d D) D) 4=[1,6,14,1+2*w] :=
    (four_prefix_congr _ _ W (by omega) hDc).trans hcHead
  have hdList : [nextColumns (columnSum d D) D 0,nextColumns (columnSum d D) D 1,
    nextColumns (columnSum d D) D 2,nextColumns (columnSum d D) D 3]=[1,6,14,1+2*w] := hdNext
  have hd0 := (List.cons.inj hdList).1
  have hd1 := (List.cons.inj (List.cons.inj hdList).2).1
  have hd2 := (List.cons.inj (List.cons.inj (List.cons.inj hdList).2).2).1
  have hd3 := (List.cons.inj (List.cons.inj
    (List.cons.inj (List.cons.inj hdList).2).2).2).1
  have hSmall : nextColumns (columnSum d D) D 3≤3 := by omega
  exact one_six_fourteen_small_impossible (columnSum d D) D hDd hD hd0 hd1 hd2 hSmall

theorem same_retained_source35_first_bit_zero
    (t L : Nat) (q z dy dx r : Nat → Nat) (u v w H : Nat)
    (ht : 110 ≤ t)
    (hOld : DonorNongrowingRows t L q z dy dx r u v w H) :
    (DonorNongrowingRows t L q z dy dx r u v w H ∧
      (u=1 → v=1) ∧ u≤v) ∧ u=0 := by
  have hOrdered :=
    P196Research82.Source35RetainedA17OrderedBits.same_retained_source35_ordered_bits
      t L q z dy dx r u v w H ht hOld
  refine ⟨hOrdered,?_⟩
  have hCopy := hOrdered.1
  obtain ⟨_hz,_hzNG,_hzWidth,_hzHead,_hzLow,_hzHigh,_hzDigits,_hzColumns,
    _hdy,_hdyNG,_hdyWidth,_hdyHead,_hdyLow,_hdyHigh,_hdyDigits,_hdyColumns,
    _hdx,_hdxNG,_hdxWidth,_hdxHead,_hdxLow,_hdxHigh,_hdxDigits,_hdxColumns,
    hr,_hrG,_hrWidth,hrHead,_hrLow,_hrHigh,_hrDigits,_hrColumns,
    huBound,_hvBound,hwBound,_hHBound,_hwv,_hwH⟩ := hCopy
  have hUCases : u=0 ∨ u=1 := by omega
  rcases hUCases with hu | hu
  · exact hu
  · exfalso
    have hv : v=1 := hOrdered.2.1 hu
    have hp : wordPrefix (columnSum r (L-1)) 4=[10,13,15,9*w] := by
      simpa only [hu,hv,Nat.mul_one,Nat.reduceAdd] using hrHead
    obtain ⟨e,Wbound,hBound,hLower,_hUpper⟩ := numeric196_width_bounds (t-17)
    have hWidth := (SevenColumnKernel.PalindromeBridge.canonical_unique hBound hr).1
    have hW : 26 ≤ L-1 := by omega
    exact actual_ten_thirteen_fifteen_nine_bit_false
      (t-17) (L-1) w r (by omega) (by omega) hr hwBound hp

#print axioms incoming_ten_thirteen_fifteen_nine_bit
#print axioms incoming_five_six_seventeen_nine_bit
#print axioms incoming_two_thirteen_eight_four_bit
#print axioms actual_ten_thirteen_fifteen_nine_bit_false
#print axioms same_retained_source35_first_bit_zero

end P196Research82.Source35RetainedA17FirstBitZero
