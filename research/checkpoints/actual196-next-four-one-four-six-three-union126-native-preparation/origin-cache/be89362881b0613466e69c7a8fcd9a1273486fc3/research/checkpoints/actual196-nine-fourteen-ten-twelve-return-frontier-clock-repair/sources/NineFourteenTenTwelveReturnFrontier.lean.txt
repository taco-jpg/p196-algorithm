import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Complete incoming frontier for actual [9,14,10,12].
The first growing predecessor and the full first-nongrowing chain are both
retained, with SAME canonical witnesses, exact clocks, complete column joins
and both carry vectors. The latter chain reaches actual [2,8,12,7], whose
growing and nongrowing alternatives are both retained. This is a necessary
history cover, not an occurrence claim or a resolution of original196.
-/
namespace P196.Actual196NongrowthAdjacency.NineFourteenTenTwelveReturnFrontier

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

private theorem growing_head_nine
    (x a b : Nat) (h : GrowingHead x a b 9) :
    x = 18 ∧ a = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _he, _ht⟩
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

private theorem ng_zero_zero
    (x y a b : Nat) (hn : NgCell x 0 0 y a b) :
    x = y/2 ∧ a = 0 ∧ b = y%2 := by
  rcases hn with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem canonical_clock_width_upper
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) :
    2*W ≤ k+7 := by
  obtain ⟨e,L,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hwidth : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e L he)
  omega

private theorem actual_positive_clock
    (k W : Nat) (d : Nat → Nat)
    (hc : Canonical (orbit 196 k) d W) (_hW : 5 ≤ W) : 0 < k := by
  have _hclock := canonical_clock_width_upper k W d hc
  omega

private theorem ng_0_1_14
    (x a b : Nat) (h : NgCell x 0 1 14 a b) :
    x = 17 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_ten_third
    (x b c d : Nat) (_hx : x ≤ 18)
    (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hback : c = (x+d)/10)
    (_hout : (x+b)%10 + (5+9*b+c)%10 = 10) :
    x = 5+9*c := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem ng_returned_third
    (x a b v : Nat) (hv : v ≤ 1) (h : NgCell x 1 0 (1+9*v) a b) :
    x = 4*v ∧ a = 0 ∧ b = v := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hvCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at * <;>
    omega

private theorem ng_0_1_4 (x a b : Nat)
    (h : NgCell x 0 1 4 a b) :
    x = 12 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_twelve_after_six
    (x b c d : Nat) (_hx : x ≤ 18)
    (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hback : c = (x+d)/10)
    (_hout : (x+b)%10 + (6+9*b+c)%10 = 12) :
    x = 6+9*c := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem ng_zero_one_twelve
    (x a b : Nat) (h : NgCell x 0 1 12 a b) :
    x = 16 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem ng_one_zero_sixteen
    (x a b : Nat) (h : NgCell x 1 0 16 a b) :
    x = 7 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩
  omega

private theorem growing_twelve_after_five
    (x b c d : Nat) (_hx : x ≤ 18)
    (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hback : c = (x+d)/10)
    (_hout : (x+b)%10+(5+9*b+c)%10 = 12) :
    x = 7+9*c := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    simp only [Nat.zero_add,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem growing_seven_after_six
    (x b c d : Nat) (_hx : x ≤ 18)
    (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hback : c = (x+d)/10)
    (_hout : (x+b)%10+(6+9*b+c)%10 = 7) :
    x = 1+9*c := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    simp only [Nat.zero_add,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd,
      Nat.reduceMod] at _hback _hout ⊢ <;> omega

private theorem four_prefix_width_seven
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h03 : p 0 ≠ p 3) (h13 : p 1 ≠ p 3) (h23 : p 2 ≠ p 3) :
    7 ≤ L := by
  by_cases hlarge : 7 ≤ L
  · exact hlarge
  · apply False.elim
    have hc : L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hc with rfl | rfl | rfl
    · exact h03 (ha.2.2.2.1 0 (by decide))
    · exact h13 (ha.2.2.2.1 1 (by decide))
    · exact h23 (ha.2.2.2.1 2 (by decide))

private theorem one_four_six_three_width_nine
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : p 0 = 1) (h1 : p 1 = 4) (h2 : p 2 = 6) (h3 : p 3 = 3)
    (hl4 : carry p 4 = 0) (hh4 : carry p (L-4) = 1) : 9 ≤ L := by
  have hL7 := four_prefix_width_seven p L ha hL
    (by omega) (by omega) (by omega)
  by_cases hlarge : 9 ≤ L
  · exact hlarge
  · apply False.elim
    have hc : L = 7 ∨ L = 8 := by omega
    rcases hc with rfl | rfl
    · have hcentral := ha.2.2.2.2 3 (by decide) (by decide)
      rw [h3] at hcentral
      omega
    · change carry p 4 = 1 at hh4
      omega

private theorem nongrowing_nine_fourteen_ten_twelve
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 10) (h3 : nextColumns p L 3 = 12) :
    p 0 = 4 ∧ p 1 = 17 ∧ p 2 = 4 ∧ p 3 = 16 ∧
    carry p 1 = 0 ∧ carry p 2 = 1 ∧ carry p 3 = 0 ∧ carry p 4 = 1 ∧
    carry p (L-1) = 1 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 1 ∧ carry p (L-4) = 0 := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ :
      p 0 = 4 ∧ carry p 1 = 0 ∧ carry p (L-1) = 1 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_zero_zero (p 0) 9 (carry p 1) (carry p (L-1))
        (ng_cell p L 0 0 0 9 ha (by omega) hng hl0 hh0 h0))
  obtain ⟨hp1,hl2,hh2⟩ :
      p 1 = 17 ∧ carry p 2 = 1 ∧ carry p (L-2) = 0 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_0_1_14 (p 1) (carry p 2) (carry p (L-2))
        (ng_cell p L 1 0 1 14 ha (by omega) hng hl1 hh1 h1))
  obtain ⟨hp2,hl3,hh3⟩ :
      p 2 = 4 ∧ carry p 3 = 0 ∧ carry p (L-3) = 1 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_returned_third (p 2) (carry p 3) (carry p (L-3)) 1 (by decide)
        (ng_cell p L 2 1 0 10 ha (by omega) hng hl2 hh2 h2))
  obtain ⟨hp3,hl4,hh4⟩ :
      p 3 = 16 ∧ carry p 4 = 1 ∧ carry p (L-4) = 0 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_zero_one_twelve (p 3) (carry p 4) (carry p (L-4))
        (ng_cell p L 3 0 1 12 ha (by omega) hng hl3 hh3 h3))
  exact ⟨hp0,hp1,hp2,hp3,hl1,hl2,hl3,hl4,hh1,hh2,hh3,hh4⟩

private theorem nongrowing_four_seventeen_four_sixteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 17)
    (h2 : nextColumns p L 2 = 4) (h3 : nextColumns p L 3 = 16) :
    p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 12 ∧ p 3 = 7 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧ carry p 4 = 0 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0 ∧ carry p (L-4) = 1 := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ :
      p 0 = 2 ∧ carry p 1 = 0 ∧ carry p (L-1) = 0 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_zero_zero (p 0) 4 (carry p 1) (carry p (L-1))
        (ng_cell p L 0 0 0 4 ha (by omega) hng hl0 hh0 h0))
  obtain ⟨hp1,hl2,hh2⟩ :
      p 1 = 8 ∧ carry p 2 = 0 ∧ carry p (L-2) = 1 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_zero_zero (p 1) 17 (carry p 2) (carry p (L-2))
        (ng_cell p L 1 0 0 17 ha (by omega) hng hl1 hh1 h1))
  obtain ⟨hp2,hl3,hh3⟩ :
      p 2 = 12 ∧ carry p 3 = 1 ∧ carry p (L-3) = 0 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_0_1_4 (p 2) (carry p 3) (carry p (L-3))
        (ng_cell p L 2 0 1 4 ha (by omega) hng hl2 hh2 h2))
  obtain ⟨hp3,hl4,hh4⟩ :
      p 3 = 7 ∧ carry p 4 = 0 ∧ carry p (L-4) = 1 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_one_zero_sixteen (p 3) (carry p 4) (carry p (L-4))
        (ng_cell p L 3 1 0 16 ha (by omega) hng hl3 hh3 h3))
  exact ⟨hp0,hp1,hp2,hp3,hl1,hl2,hl3,hl4,hh1,hh2,hh3,hh4⟩

private theorem nongrowing_two_eight_twelve_seven
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 12) (h3 : nextColumns p L 3 = 7) :
    p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 6 ∧ p 3 = 3 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 0 ∧ carry p (L-4) = 1 := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ :
      p 0 = 1 ∧ carry p 1 = 0 ∧ carry p (L-1) = 0 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_zero_zero (p 0) 2 (carry p 1) (carry p (L-1))
        (ng_cell p L 0 0 0 2 ha (by omega) hng hl0 hh0 h0))
  obtain ⟨hp1,hl2,hh2⟩ :
      p 1 = 4 ∧ carry p 2 = 0 ∧ carry p (L-2) = 0 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_zero_zero (p 1) 8 (carry p 2) (carry p (L-2))
        (ng_cell p L 1 0 0 8 ha (by omega) hng hl1 hh1 h1))
  obtain ⟨hp2,hl3,hh3⟩ :
      p 2 = 6 ∧ carry p 3 = 0 ∧ carry p (L-3) = 0 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_zero_zero (p 2) 12 (carry p 3) (carry p (L-3))
        (ng_cell p L 2 0 0 12 ha (by omega) hng hl2 hh2 h2))
  obtain ⟨hp3,hl4,hh4⟩ :
      p 3 = 3 ∧ carry p 4 = 0 ∧ carry p (L-4) = 1 := by
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using
      (ng_zero_zero (p 3) 7 (carry p 4) (carry p (L-4))
        (ng_cell p L 3 0 0 7 ha (by omega) hng hl3 hh3 h3))
  exact ⟨hp0,hp1,hp2,hp3,hl1,hl2,hl3,hl4,hh1,hh2,hh3,hh4⟩

private theorem growing_nine_fourteen_ten_twelve
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 9) (h1 : nextColumns p L 1 = 14)
    (h2 : nextColumns p L 2 = 10) (h3 : nextColumns p L 3 = 12) :
    7 ≤ L ∧ ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
      [p 0,p 1,p 2,p 3] = [18,5+9*b,5+9*c,7+9*e] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,b,c,e] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [1,b,c,e,f] ∧
      (L = 7 → e = 1 ∧ f = c) ∧ (L = 8 → f = e) := by
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0,hl1⟩ := growing_head_nine
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 9 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := growing_fourteen_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = carry p (L-1) := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1,hl1] at ht
    exact ht.trans (affine_low_carry 5 (carry p (L-1)) 1
      (by decide) (by decide) hb (by decide))
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := growing_ten_third
    (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hb hc hd
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hp2,hl2] at ht
    exact ht.trans (affine_low_carry 5 (carry p (L-2)) (carry p (L-1))
      (by decide) (by decide) hc hb)
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3+carry p 3)%10+(p 2+carry p (L-3))%10 at he3
  rw [h3,hp2,hl3] at he3
  have hp3 := growing_twelve_after_five
    (p 3) (carry p (L-2)) (carry p (L-3)) (carry p (L-4))
    (ha.2.2.1 3 (by omega)) hc hd he
    (high_transition p L 3 ha (by omega)) he3.symm
  have hl4 : carry p 4 = carry p (L-3) := by
    have ht := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
    rw [hp3,hl3] at ht
    exact ht.trans (affine_low_carry 7 (carry p (L-3)) (carry p (L-2))
      (by decide) (by decide) hd hc)
  have hL7 := four_prefix_width_seven p L ha hL
    (by omega) (by omega) (by omega)
  have hseven : L = 7 →
      carry p (L-3) = 1 ∧ carry p (L-4) = carry p (L-2) := by
    intro hseven
    have hcentral := ha.2.2.2.2 3 (by omega) (by omega)
    rw [hp3] at hcentral
    have hd1 : carry p (L-3) = 1 := by omega
    have hind : L-4 = 3 := by omega
    refine ⟨hd1,?_⟩
    rw [hind]
    exact hl3
  have height : L = 8 → carry p (L-4) = carry p (L-3) := by
    intro height
    have hind : L-4 = 4 := by omega
    rw [hind]
    exact hl4
  exact ⟨hL7,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4),
    hb,hc,hd,he,
    by simp only [hp0,hp1,hp2,hp3],
    by simp only [hl0,hl1,hl2,hl3,hl4],
    by simp only [hg],hseven,height⟩

private theorem growing_two_eight_twelve_seven
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 12) (h3 : nextColumns p L 3 = 7) :
    7 ≤ L ∧ ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
      [p 0,p 1,p 2,p 3] = [11,6+9*b,6+9*c,1+9*e] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3,carry p 4] = [0,1,b,c,e] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4)] = [1,b,c,e,f] ∧
      (L = 7 → e = 1 ∧ f = c) ∧ (L = 8 → f = e) := by
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0,hl1⟩ := growing_head_small
    (p 0) (carry p 1) (carry p (L-1)) 2 (by decide) (by decide)
    (growing_head p L 2 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have he := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1+carry p 1)%10+(p 0+carry p (L-1))%10 at he1
  rw [h1,hp0,hl1] at he1
  have hp1 := growing_eight_second
    (p 1) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb hc
    (high_transition p L 1 ha (by omega)) he1.symm
  have hl2 : carry p 2 = carry p (L-1) := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    rw [hp1,hl1] at ht
    exact ht.trans (affine_low_carry 6 (carry p (L-1)) 1
      (by decide) (by decide) hb (by decide))
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2+carry p 2)%10+(p 1+carry p (L-2))%10 at he2
  rw [h2,hp1,hl2] at he2
  have hp2 := growing_twelve_after_six
    (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hb hc hd
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hp2,hl2] at ht
    exact ht.trans (affine_low_carry 6 (carry p (L-2)) (carry p (L-1))
      (by decide) (by decide) hc hb)
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3+carry p 3)%10+(p 2+carry p (L-3))%10 at he3
  rw [h3,hp2,hl3] at he3
  have hp3 := growing_seven_after_six
    (p 3) (carry p (L-2)) (carry p (L-3)) (carry p (L-4))
    (ha.2.2.1 3 (by omega)) hc hd he
    (high_transition p L 3 ha (by omega)) he3.symm
  have hl4 : carry p 4 = carry p (L-3) := by
    have ht := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
    rw [hp3,hl3] at ht
    exact ht.trans (affine_low_carry 1 (carry p (L-3)) (carry p (L-2))
      (by decide) (by decide) hd hc)
  have hL7 := four_prefix_width_seven p L ha hL
    (by omega) (by omega) (by omega)
  have hseven : L = 7 →
      carry p (L-3) = 1 ∧ carry p (L-4) = carry p (L-2) := by
    intro hseven
    have hcentral := ha.2.2.2.2 3 (by omega) (by omega)
    rw [hp3] at hcentral
    have hd1 : carry p (L-3) = 1 := by omega
    have hind : L-4 = 3 := by omega
    refine ⟨hd1,?_⟩
    rw [hind]
    exact hl3
  have height : L = 8 → carry p (L-4) = carry p (L-3) := by
    intro height
    have hind : L-4 = 4 := by omega
    rw [hind]
    exact hl4
  exact ⟨hL7,carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4),
    hb,hc,hd,he,
    by simp only [hp0,hp1,hp2,hp3],
    by simp only [hl0,hl1,hl2,hl3,hl4],
    by simp only [hg],hseven,height⟩

private theorem actual_four_seventeen_four_sixteen_ng_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 4) (h1 : columnSum d W 1 = 17)
    (h2 : columnSum d W 2 = 4) (h3 : columnSum d W 3 = 16) :
    ∃ p : Nat → Nat,
      Canonical (orbit 196 (k-1)) p W ∧ Admissible W (columnSum p W) ∧
      carry (columnSum p W) W = 0 ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] = [2,8,12,7] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,
       carry (columnSum p W) 2,carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,0,1,0] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
       carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),carry (columnSum p W) (W-4)] = [0,0,1,0,1] := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  have ho3 := (hjoin 3 (by omega)).trans h3
  have hng : carry (columnSum p L) L = 0 := by
    by_cases hzero : carry (columnSum p L) L = 0
    · exact hzero
    · have hbound := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry (columnSum p L) L = 1 := by omega
      exact False.elim (growing_four_seventeen_impossible (columnSum p L) L ha hL hg ho0 ho1)
  have hLW : L = W := by simpa only [nextWidth,if_pos hng] using hnext
  subst L
  obtain ⟨hp0,hp1,hp2,hp3,hl1,hl2,hl3,hl4,hh1,hh2,hh3,hh4⟩ :=
    nongrowing_four_seventeen_four_sixteen (columnSum p W) W ha hL hng ho0 ho1 ho2 ho3
  have hl0 : carry (columnSum p W) 0 = 0 := rfl
  refine ⟨p,hcanP,ha,hng,hjoin,?_,?_,?_⟩
  · simp only [hp0,hp1,hp2,hp3]
  · simp only [hl0,hl1,hl2,hl3,hl4]
  · simp only [hng,hh1,hh2,hh3,hh4]

private theorem actual_nine_fourteen_ten_twelve_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 10) (h3 : columnSum d W 3 = 12) :
    0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ L : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧ 4 ≤ L ∧
        nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
        ((L = W ∧ carry (columnSum p L) L = 0 ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] = [4,17,4,16] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,0,1,0,1] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [0,1,0,1,0]) ∨
         (L+1 = W ∧ carry (columnSum p L) L = 1 ∧ 7 ≤ L ∧
          ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] = [18,5+9*b,5+9*c,7+9*e] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,1,b,c,e] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [1,b,c,e,f] ∧
          (L = 7 → e = 1 ∧ f = c) ∧ (L = 8 → f = e))) := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  have ho3 := (hjoin 3 (by omega)).trans h3
  refine ⟨hk,by omega,p,L,hcanP,ha,hL,hnext,hjoin,?_⟩
  by_cases hng : carry (columnSum p L) L = 0
  · have hLW : L = W := by simpa only [nextWidth,if_pos hng] using hnext
    obtain ⟨hp0,hp1,hp2,hp3,hl1,hl2,hl3,hl4,hh1,hh2,hh3,hh4⟩ :=
      nongrowing_nine_fourteen_ten_twelve (columnSum p L) L ha hL hng ho0 ho1 ho2 ho3
    have hl0 : carry (columnSum p L) 0 = 0 := rfl
    exact Or.inl ⟨hLW,hng,
      by simp only [hp0,hp1,hp2,hp3],
      by simp only [hl0,hl1,hl2,hl3,hl4],
      by simp only [hng,hh1,hh2,hh3,hh4]⟩
  · have hbound := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    have hplus : L+1 = W := by simpa only [nextWidth,if_neg hng] using hnext
    obtain ⟨hL7,hprofile⟩ := growing_nine_fourteen_ten_twelve
      (columnSum p L) L ha hL hg ho0 ho1 ho2 ho3
    exact Or.inr ⟨hplus,hg,hL7,hprofile⟩

private theorem actual_two_eight_twelve_seven_incoming
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 8)
    (h2 : columnSum d W 2 = 12) (h3 : columnSum d W 3 = 7) :
    0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ L : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧ 4 ≤ L ∧
        nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
        ((L = W ∧ carry (columnSum p L) L = 0 ∧ 9 ≤ L ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] = [1,4,6,3] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,0,0,0,0] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [0,0,0,0,1]) ∨
         (L+1 = W ∧ carry (columnSum p L) L = 1 ∧ 7 ≤ L ∧
          ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] = [11,6+9*b,6+9*c,1+9*e] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,1,b,c,e] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [1,b,c,e,f] ∧
          (L = 7 → e = 1 ∧ f = c) ∧ (L = 8 → f = e))) := by
  have hk := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hcanP,ha,hL,hnext,hjoin⟩ := actual_predecessor k W d hk hcanon hW
  have ho0 := (hjoin 0 (by omega)).trans h0
  have ho1 := (hjoin 1 (by omega)).trans h1
  have ho2 := (hjoin 2 (by omega)).trans h2
  have ho3 := (hjoin 3 (by omega)).trans h3
  refine ⟨hk,by omega,p,L,hcanP,ha,hL,hnext,hjoin,?_⟩
  by_cases hng : carry (columnSum p L) L = 0
  · have hLW : L = W := by simpa only [nextWidth,if_pos hng] using hnext
    obtain ⟨hp0,hp1,hp2,hp3,hl1,hl2,hl3,hl4,hh1,hh2,hh3,hh4⟩ :=
      nongrowing_two_eight_twelve_seven (columnSum p L) L ha hL hng ho0 ho1 ho2 ho3
    have hl0 : carry (columnSum p L) 0 = 0 := rfl
    have hL9 := one_four_six_three_width_nine (columnSum p L) L ha hL
      hp0 hp1 hp2 hp3 hl4 hh4
    exact Or.inl ⟨hLW,hng,hL9,
      by simp only [hp0,hp1,hp2,hp3],
      by simp only [hl0,hl1,hl2,hl3,hl4],
      by simp only [hng,hh1,hh2,hh3,hh4]⟩
  · have hbound := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum p L) L = 1 := by omega
    have hplus : L+1 = W := by simpa only [nextWidth,if_neg hng] using hnext
    obtain ⟨hL7,hprofile⟩ := growing_two_eight_twelve_seven
      (columnSum p L) L ha hL hg ho0 ho1 ho2 ho3
    exact Or.inr ⟨hplus,hg,hL7,hprofile⟩

private theorem frontier_clock_rewrites (k : Nat) :
    (k-1)-1 = k-2 ∧ (k-2)-1 = k-3 := by
  omega

private theorem frontier_clock_bounds (k : Nat) (hk : 0 < k-2) :
    3 ≤ k ∧ (k-2) < (k-1) ∧ (k-3) < (k-2) := by
  omega

theorem actual196_nine_fourteen_ten_twelve_return_frontier
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 10) (h3 : columnSum d W 3 = 12) :
    8 ≤ W ∧ 0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ L : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧ 4 ≤ L ∧
        nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
        ((L = W ∧ carry (columnSum p L) L = 0 ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] = [4,17,4,16] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,0,1,0,1] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [0,1,0,1,0] ∧
          3 ≤ k ∧ (k-2) < (k-1) ∧ (k-3) < (k-2) ∧
          ∃ q r : Nat → Nat, ∃ M : Nat,
            Canonical (orbit 196 (k-2)) q W ∧ Admissible W (columnSum q W) ∧
            carry (columnSum q W) W = 0 ∧
            (∀ i : Nat, i < W → nextColumns (columnSum q W) W i = columnSum p L i) ∧
            [columnSum q W 0,columnSum q W 1,columnSum q W 2,columnSum q W 3] = [2,8,12,7] ∧
            [carry (columnSum q W) 0,carry (columnSum q W) 1,
           carry (columnSum q W) 2,carry (columnSum q W) 3,
           carry (columnSum q W) 4] = [0,0,0,1,0] ∧
            [carry (columnSum q W) W,carry (columnSum q W) (W-1),
           carry (columnSum q W) (W-2),carry (columnSum q W) (W-3),
           carry (columnSum q W) (W-4)] = [0,0,1,0,1] ∧
            Canonical (orbit 196 (k-3)) r M ∧ Admissible M (columnSum r M) ∧ 4 ≤ M ∧
            nextWidth (columnSum r M) M = W ∧
            (∀ i : Nat, i < W → nextColumns (columnSum r M) M i = columnSum q W i) ∧
            ((M = W ∧ carry (columnSum r M) M = 0 ∧ 9 ≤ M ∧
          [columnSum r M 0,columnSum r M 1,columnSum r M 2,columnSum r M 3] = [1,4,6,3] ∧
          [carry (columnSum r M) 0,carry (columnSum r M) 1,
           carry (columnSum r M) 2,carry (columnSum r M) 3,
           carry (columnSum r M) 4] = [0,0,0,0,0] ∧
          [carry (columnSum r M) M,carry (columnSum r M) (M-1),
           carry (columnSum r M) (M-2),carry (columnSum r M) (M-3),
           carry (columnSum r M) (M-4)] = [0,0,0,0,1]) ∨
             (M+1 = W ∧ carry (columnSum r M) M = 1 ∧ 7 ≤ M ∧
          ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
          [columnSum r M 0,columnSum r M 1,columnSum r M 2,columnSum r M 3] = [11,6+9*b,6+9*c,1+9*e] ∧
          [carry (columnSum r M) 0,carry (columnSum r M) 1,
           carry (columnSum r M) 2,carry (columnSum r M) 3,
           carry (columnSum r M) 4] = [0,1,b,c,e] ∧
          [carry (columnSum r M) M,carry (columnSum r M) (M-1),
           carry (columnSum r M) (M-2),carry (columnSum r M) (M-3),
           carry (columnSum r M) (M-4)] = [1,b,c,e,f] ∧
          (M = 7 → e = 1 ∧ f = c) ∧ (M = 8 → f = e)))) ∨
         (L+1 = W ∧ carry (columnSum p L) L = 1 ∧ 7 ≤ L ∧
          ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] = [18,5+9*b,5+9*c,7+9*e] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,1,b,c,e] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [1,b,c,e,f] ∧
          (L = 7 → e = 1 ∧ f = c) ∧ (L = 8 → f = e))) := by
  obtain ⟨hk,hstrict,p,L,hcanP,haP,hLP,hnextP,hjoinP,hP⟩ :=
    actual_nine_fourteen_ten_twelve_incoming k W d hcanon hW h0 h1 h2 h3
  rcases hP with hngCase | hgCase
  · rcases hngCase with ⟨hLW,hngP,hpreP,hlowP,hhighP⟩
    subst L
    have hp := hpreP
    simp only [List.cons.injEq,and_true] at hp
    obtain ⟨q,hcanQ,haQ,hngQ,hjoinQ,hpreQ,hlowQ,hhighQ⟩ :=
      actual_four_seventeen_four_sixteen_ng_predecessor
        (k-1) W p hcanP hW hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    have hclock2 : (k-1)-1 = k-2 := (frontier_clock_rewrites k).1
    rw [hclock2] at hcanQ
    have hq := hpreQ
    simp only [List.cons.injEq,and_true] at hq
    obtain ⟨hkQ,_hstrictQ,r,M,hcanR,haR,hMR,hnextR,hjoinR,hR⟩ :=
      actual_two_eight_twelve_seven_incoming
        (k-2) W q hcanQ hW hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    have hclock3 : (k-2)-1 = k-3 := (frontier_clock_rewrites k).2
    rw [hclock3] at hcanR
    have hW8 : 8 ≤ W := by
      rcases hR with ⟨hMW,_hngR,hM9,_rest⟩ | ⟨hplus,_hgR,hM7,_rest⟩
      · exact hMW ▸ (Nat.le_trans (by decide : 8 ≤ 9) hM9)
      · have hb : 8 ≤ M+1 := Nat.add_le_add_right hM7 1
        exact hplus ▸ hb
    have hclocks := frontier_clock_bounds k hkQ
    refine ⟨hW8,hk,hstrict,p,W,hcanP,haP,hLP,hnextP,hjoinP,Or.inl ?_⟩
    exact ⟨rfl,hngP,hpreP,hlowP,hhighP,hclocks.1,hclocks.2.1,hclocks.2.2,
      q,r,M,hcanQ,haQ,hngQ,hjoinQ,hpreQ,hlowQ,hhighQ,
      hcanR,haR,hMR,hnextR,hjoinR,hR⟩
  · have hW8 : 8 ≤ W := by
      rcases hgCase with ⟨hplus,_hgP,hL7,_rest⟩
      have hb : 8 ≤ L+1 := Nat.add_le_add_right hL7 1
      exact hplus ▸ hb
    exact ⟨hW8,hk,hstrict,p,L,hcanP,haP,hLP,hnextP,hjoinP,Or.inr hgCase⟩

theorem actual196_nine_fourteen_ten_twelve_width_lower
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 10) (h3 : columnSum d W 3 = 12) :
    8 ≤ W := by
  exact (actual196_nine_fourteen_ten_twelve_return_frontier
    k W d hcanon hW h0 h1 h2 h3).1

end P196.Actual196NongrowthAdjacency.NineFourteenTenTwelveReturnFrontier

#print axioms P196.Actual196NongrowthAdjacency.NineFourteenTenTwelveReturnFrontier.actual196_nine_fourteen_ten_twelve_return_frontier
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenTenTwelveReturnFrontier.actual196_nine_fourteen_ten_twelve_width_lower
