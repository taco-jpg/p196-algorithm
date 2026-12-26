import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.NineFourteenOneTwoObstruction

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Four-step obstruction for the SAME actual196 prefix [9,14,1,2].
The first three predecessors are forced nongrowing at the same width.
Their prefixes are [4,17,0,1], [2,8,10,0], [1,4,5,0].
The final prefix has no incoming admissible image. Source-only until native
compilation, official same-object replay and the complete imported audit. -/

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

private theorem ng_0_1_14
    (x a b : Nat) (h : NgCell x 0 1 14 a b) :
    x = 17 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_fourteen_second
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (18+b)%10 = 14) :
    x = 5+9*b := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 8 = 14 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 8 = 14 at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 9 = 14 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 9 = 14 at _hout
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

private theorem ng_0_0_4 (x a b : Nat)
    (h : NgCell x 0 0 4 a b) :
    x = 2 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_17 (x a b : Nat)
    (h : NgCell x 0 0 17 a b) :
    x = 8 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_four (x a b : Nat) (h : GrowingHead x a b 4) :
    x = 13 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem growing_four_seventeen_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 17) : False := by
  obtain ⟨hp0, hc1⟩ := growing_head_four
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 4 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have he := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he
  rw [h1, hp0, hc1] at he
  have hm := Nat.mod_lt (p 1 + 1) (by decide : 0 < 10)
  omega

private theorem ng_1_0_1
    (x a b : Nat) (h : NgCell x 1 0 1 a b) :
    x = 0 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_2
    (x a b : Nat) (h : NgCell x 0 0 2 a b) :
    x = 1 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_0
    (x a b : Nat) (h : NgCell x 0 1 0 a b) :
    x = 10 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_8
    (x a b : Nat) (h : NgCell x 0 0 8 a b) :
    x = 4 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_10
    (x a b : Nat) (h : NgCell x 0 0 10 a b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_0
    (x a b : Nat) (h : NgCell x 0 0 0 a b) :
    x = 0 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_head_one_impossible
    (x a b : Nat) (hx : 0 < x) (h : NgCell x 0 0 1 a b) : False := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_head_small
    (x a b y : Nat) (hy0 : 1 ≤ y) (hy9 : y ≤ 9)
    (h : GrowingHead x a b y) :
    x = y+9 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
  omega

private theorem affine_low_carry
    (r b c : Nat) (hr0 : 1 ≤ r) (hr8 : r ≤ 8)
    (hb : b ≤ 1) (hc : c ≤ 1) :
    (r+9*b+c)/10 = b := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega

private theorem zero_delayed_emission_impossible
    (x r b c : Nat) (hr2 : 2 ≤ r) (hr8 : r ≤ 8)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (h : (x+b)%10 + (r+9*b+c)%10 = 0) : False := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h <;> omega

private theorem small_growing_output_impossible
    (x b c y : Nat) (hb : b ≤ 1) (hc : c ≤ 1) (hy : y ≤ 2)
    (hout : (x+b)%10 + (5+9*b+c)%10 = y) : False := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at hout <;> omega

private theorem growing_eight_second
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (11+b)%10 = 8) :
    x = 6+9*b := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem growing_four_second
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (10+b)%10 = 4) :
    x = 3+9*b := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem growing_ten_after_six
    (x b c d : Nat) (_hx : x ≤ 18)
    (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hback : c = (x+d)/10)
    (_hout : (x+b)%10 + (6+9*b+c)%10 = 10) :
    x = 4+9*c := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem growing_five_after_three
    (x b c d : Nat) (_hx : x ≤ 18)
    (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hback : c = (x+d)/10)
    (_hout : (x+b)%10 + (3+9*b+c)%10 = 5) :
    x = 2+9*c := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem nongrowing_nine_fourteen_one_two
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 1) (h3 : nextColumns p L 3 = 2) :
    p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 0 ∧ p 3 = 1 := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_9
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 9 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_1_14
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 1 14 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_1_0_1
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 1 0 1 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hl4, hh4⟩ := ng_0_0_2
    (p 3) (carry p 4) (carry p (L-4))
    (ng_cell p L 3 0 0 2 ha (by omega) hng hl3 hh3 h3)
  exact ⟨hp0, hp1, hp2, hp3⟩

private theorem nongrowing_four_seventeen_zero_one
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 17)
    (h2 : nextColumns p L 2 = 0) (h3 : nextColumns p L 3 = 1) :
    p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 10 ∧ p 3 = 0 := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_4
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 4 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_0_17
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 0 17 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_0_1_0
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 0 1 0 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hl4, hh4⟩ := ng_1_0_1
    (p 3) (carry p 4) (carry p (L-4))
    (ng_cell p L 3 1 0 1 ha (by omega) hng hl3 hh3 h3)
  exact ⟨hp0, hp1, hp2, hp3⟩

private theorem nongrowing_two_eight_ten_zero
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 10) (h3 : nextColumns p L 3 = 0) :
    p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 5 ∧ p 3 = 0 := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_2
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 2 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_0_8
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 0 8 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_0_0_10
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 0 0 10 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hl4, hh4⟩ := ng_0_0_0
    (p 3) (carry p 4) (carry p (L-4))
    (ng_cell p L 3 0 0 0 ha (by omega) hng hl3 hh3 h3)
  exact ⟨hp0, hp1, hp2, hp3⟩

private theorem growing_nine_fourteen_one_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 1) : False := by
  obtain ⟨hp0, hl1⟩ := growing_head_small
    (p 0) (carry p 1) (carry p (L-1)) 9
    (by decide) (by decide) (growing_head p L 9 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hl1] at he1
  have hp1 := growing_fourteen_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = carry p (L-1) := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1, hl1] at ht
    exact ht.trans (affine_low_carry 5 (carry p (L-1)) 1
      (by decide) (by decide) hb (by decide))
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2, hp1, hl2] at he2
  exact small_growing_output_impossible
    (p 2) (carry p (L-1)) (carry p (L-2)) 1 hb hc (by decide) he2.symm

private theorem growing_two_eight_ten_zero_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 10) (h3 : nextColumns p L 3 = 0) : False := by
  obtain ⟨hp0, hl1⟩ := growing_head_small
    (p 0) (carry p 1) (carry p (L-1)) 2
    (by decide) (by decide) (growing_head p L 2 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hl1] at he1
  have hp1 := growing_eight_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = carry p (L-1) := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1, hl1] at ht
    exact ht.trans (affine_low_carry 6 (carry p (L-1)) 1
      (by decide) (by decide) hb (by decide))
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2, hp1, hl2] at he2
  have hp2 := growing_ten_after_six
    (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hb hc hd
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hp2, hl2] at ht
    exact ht.trans (affine_low_carry 4 (carry p (L-2)) (carry p (L-1))
      (by decide) (by decide) hc hb)
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [h3, hp2, hl3] at he3
  exact zero_delayed_emission_impossible
    (p 3) 4 (carry p (L-2)) (carry p (L-3))
    (by decide) (by decide) hc hd he3.symm

private theorem growing_one_four_five_zero_impossible
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 5) (h3 : nextColumns p L 3 = 0) : False := by
  obtain ⟨hp0, hl1⟩ := growing_head_small
    (p 0) (carry p 1) (carry p (L-1)) 1
    (by decide) (by decide) (growing_head p L 1 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hl1] at he1
  have hp1 := growing_four_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = carry p (L-1) := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1, hl1] at ht
    exact ht.trans (affine_low_carry 3 (carry p (L-1)) 1
      (by decide) (by decide) hb (by decide))
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2, hp1, hl2] at he2
  have hp2 := growing_five_after_three
    (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hb hc hd
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hp2, hl2] at ht
    exact ht.trans (affine_low_carry 2 (carry p (L-2)) (carry p (L-1))
      (by decide) (by decide) hc hb)
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [h3, hp2, hl3] at he3
  exact zero_delayed_emission_impossible
    (p 3) 2 (carry p (L-2)) (carry p (L-3))
    (by decide) (by decide) hc hd he3.symm

private theorem incoming_nine_fourteen_one_two
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 1) (h3 : nextColumns p L 3 = 2) :
    carry p L = 0 ∧ p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 0 ∧ p 3 = 1 := by
  by_cases hng : carry p L = 0
  · exact ⟨hng, nongrowing_nine_fourteen_one_two p L ha hL hng h0 h1 h2 h3⟩
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    exact False.elim (growing_nine_fourteen_one_impossible p L ha hL hg h0 h1 h2)

private theorem incoming_four_seventeen_zero_one
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 17)
    (h2 : nextColumns p L 2 = 0) (h3 : nextColumns p L 3 = 1) :
    carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 10 ∧ p 3 = 0 := by
  by_cases hng : carry p L = 0
  · exact ⟨hng, nongrowing_four_seventeen_zero_one p L ha hL hng h0 h1 h2 h3⟩
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    exact False.elim (growing_four_seventeen_impossible p L ha hL hg h0 h1)

private theorem incoming_two_eight_ten_zero
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 10) (h3 : nextColumns p L 3 = 0) :
    carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 5 ∧ p 3 = 0 := by
  by_cases hng : carry p L = 0
  · exact ⟨hng, nongrowing_two_eight_ten_zero p L ha hL hng h0 h1 h2 h3⟩
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    exact False.elim (growing_two_eight_ten_zero_impossible p L ha hL hg h0 h1 h2 h3)

private theorem no_image_one_four_five_zero
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 5) (h3 : nextColumns p L 3 = 0) : False := by
  by_cases hng : carry p L = 0
  · have hl0 : carry p 0 = 0 := rfl
    have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
    exact ng_head_one_impossible (p 0) (carry p 1) (carry p (L-1)) ha.2.1
      (ng_cell p L 0 0 0 1 ha (by omega) hng hl0 hh0 h0)
  · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry p L = 1 := by omega
    exact growing_one_four_five_zero_impossible p L ha hL hg h0 h1 h2 h3

private theorem actual_step_back
    (k W : Nat) (d : Nat → Nat) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = x0) (h1 : columnSum d W 1 = x1)
    (h2 : columnSum d W 2 = x2) (h3 : columnSum d W 3 = x3)
    (himage : ∀ (p : Nat → Nat) (L : Nat), Admissible L p → 4 ≤ L →
      nextColumns p L 0 = x0 → nextColumns p L 1 = x1 →
      nextColumns p L 2 = x2 → nextColumns p L 3 = x3 →
      carry p L = 0 ∧ p 0 = y0 ∧ p 1 = y1 ∧ p 2 = y2 ∧ p 3 = y3) :
    ∃ a : Nat → Nat, Canonical (orbit 196 (k-1)) a W ∧
      columnSum a W 0 = y0 ∧ columnSum a W 1 = y1 ∧
      columnSum a W 2 = y2 ∧ columnSum a W 3 = y3 := by
  obtain ⟨a, L, hprev, ha, hL, hstep, he⟩ :=
    actual_predecessor k W d hk hc hW
  obtain ⟨hng, hp0, hp1, hp2, hp3⟩ := himage (columnSum a L) L ha hL
    ((he 0 (by omega)).trans h0) ((he 1 (by omega)).trans h1)
    ((he 2 (by omega)).trans h2) ((he 3 (by omega)).trans h3)
  have hwidth : L = W := by
    simpa only [nextWidth, if_pos hng] using hstep
  subst L
  exact ⟨a, hprev, hp0, hp1, hp2, hp3⟩

/-- A necessary returned branch is excluded after four actual predecessor steps. -/
theorem actual196_row_cannot_have_nine_fourteen_one_two_prefix
    (k W : Nat) (d : Nat → Nat)
    (hk : 4 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 1) (h3 : columnSum d W 3 = 2) : False := by
  obtain ⟨a, ha, ha0, ha1, ha2, ha3⟩ :=
    actual_step_back k W d 9 14 1 2 4 17 0 1
      (by omega) hc hW h0 h1 h2 h3 incoming_nine_fourteen_one_two
  obtain ⟨b, hb, hb0, hb1, hb2, hb3⟩ :=
    actual_step_back (k-1) W a 4 17 0 1 2 8 10 0
      (by omega) ha hW ha0 ha1 ha2 ha3 incoming_four_seventeen_zero_one
  obtain ⟨c, hc3, hc0, hc1, hc2, hc3col⟩ :=
    actual_step_back (k-1-1) W b 2 8 10 0 1 4 5 0
      (by omega) hb hW hb0 hb1 hb2 hb3 incoming_two_eight_ten_zero
  obtain ⟨p, L, _hprev, hp, hL, _hstep, he⟩ :=
    actual_predecessor (k-1-1-1) W c (by omega) hc3 hW
  exact no_image_one_four_five_zero (columnSum p L) L hp hL
    ((he 0 (by omega)).trans hc0) ((he 1 (by omega)).trans hc1)
    ((he 2 (by omega)).trans hc2) ((he 3 (by omega)).trans hc3col)

#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwoObstruction.actual196_row_cannot_have_nine_fourteen_one_two_prefix

end P196.Actual196NongrowthAdjacency.NineFourteenOneTwoObstruction
