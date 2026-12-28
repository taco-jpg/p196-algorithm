import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile

namespace P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Necessary three-predecessor cover for the SAME actual196 canonical row
with prefix [9,14,10,2]. The first edge applies the imported public supplier.
All times, widths, whole-column joins and low/reflected carries are retained.
No occurrence, realizability, terminal, selector or exclusion is asserted.
Source-only until actual native verification. -/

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

private theorem ng_0_0_2
    (x a b : Nat) (h : NgCell x 0 0 2 a b) :
    x = 1 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_8
    (x a b : Nat) (h : NgCell x 0 0 8 a b) :
    x = 4 ∧ a = 0 ∧ b = 0 := by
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

private theorem ng_0_1_4 (x a b : Nat)
    (h : NgCell x 0 1 4 a b) :
    x = 12 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_0_11
    (x a b : Nat) (h : NgCell x 1 0 11 a b) :
    x = 5 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_12
    (x a b : Nat) (h : NgCell x 0 0 12 a b) :
    x = 6 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_5
    (x a b : Nat) (h : NgCell x 0 0 5 a b) :
    x = 2 ∧ a = 0 ∧ b = 1 := by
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

private theorem growing_five_after_affine_six
    (x c e f : Nat) (_hx : x ≤ 18)
    (_hc : c ≤ 1) (_he : e ≤ 1) (_hf : f ≤ 1)
    (_hback : e = (x+f)/10)
    (_hout : (x+c)%10 + (6+9*c+e)%10 = 5) :
    c = 1 ∧ x = 9 ∧ e = 0 ∧ f = 0 := by
  have hcCases : c = 0 ∨ c = 1 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  have hfCases : f = 0 ∨ f = 1 := by omega
  rcases hcCases with rfl | rfl
  · rcases heCases with rfl | rfl <;> rcases hfCases with rfl | rfl <;>
      simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
        Nat.reduceMod] at _hback _hout <;> omega
  · rcases heCases with rfl | rfl
    · rcases hfCases with rfl | rfl
      · have hxNine : x = 9 := by
          simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
            Nat.reduceMod] at _hback _hout
          omega
        exact ⟨rfl, hxNine, rfl, rfl⟩
      · simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
          Nat.reduceMod] at _hback _hout
        omega
    · rcases hfCases with rfl | rfl <;>
        simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
          Nat.reduceMod] at _hback _hout <;> omega

private theorem nongrowing_four_seventeen_four_eleven
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 4) (h1 : nextColumns p L 1 = 17)
    (h2 : nextColumns p L 2 = 4) (h3 : nextColumns p L 3 = 11) :
    p 0 = 2 ∧ p 1 = 8 ∧ p 2 = 12 ∧ p 3 = 5 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧ carry p 4 = 0 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧ carry p (L-3) = 0 ∧ carry p (L-4) = 0 := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_4
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 4 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_0_17
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 0 17 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_0_1_4
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 0 1 4 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hl4, hh4⟩ := ng_1_0_11
    (p 3) (carry p 4) (carry p (L-4))
    (ng_cell p L 3 1 0 11 ha (by omega) hng hl3 hh3 h3)
  exact ⟨hp0, hp1, hp2, hp3, hl1, hl2, hl3, hl4, hh1, hh2, hh3, hh4⟩

private theorem nongrowing_two_eight_twelve_five
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L) (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 12) (h3 : nextColumns p L 3 = 5) :
    p 0 = 1 ∧ p 1 = 4 ∧ p 2 = 6 ∧ p 3 = 2 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧ carry p 4 = 0 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 0 ∧ carry p (L-3) = 0 ∧ carry p (L-4) = 1 := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_2
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 2 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_0_8
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 0 8 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_0_0_12
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 0 0 12 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hp3, hl4, hh4⟩ := ng_0_0_5
    (p 3) (carry p 4) (carry p (L-4))
    (ng_cell p L 3 0 0 5 ha (by omega) hng hl3 hh3 h3)
  exact ⟨hp0, hp1, hp2, hp3, hl1, hl2, hl3, hl4, hh1, hh2, hh3, hh4⟩

private theorem growing_two_eight_twelve_five
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 8)
    (h2 : nextColumns p L 2 = 12) (h3 : nextColumns p L 3 = 5) :
    p 0 = 11 ∧ p 1 = 6+9*carry p (L-1) ∧ p 2 = 15 ∧ p 3 = 9 ∧
    carry p 1 = 1 ∧ carry p 2 = carry p (L-1) ∧
    carry p 3 = 1 ∧ carry p 4 = 1 ∧
    carry p (L-1) ≤ 1 ∧ carry p (L-2) = 1 ∧
    carry p (L-3) = 0 ∧ carry p (L-4) = 0 := by
  obtain ⟨hp0, hl1⟩ := growing_head_small
    (p 0) (carry p 1) (carry p (L-1)) 2
    (by decide) (by decide) (growing_head p L 2 ha hg h0)
  have hb := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hc := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hd := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hf := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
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
  have hp2 := growing_twelve_after_six
    (p 2) (carry p (L-1)) (carry p (L-2)) (carry p (L-3))
    (ha.2.2.1 2 (by omega)) hb hc hd
    (high_transition p L 2 ha (by omega)) he2.symm
  have hl3 : carry p 3 = carry p (L-2) := by
    have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
    rw [hp2, hl2] at ht
    exact ht.trans (affine_low_carry 6 (carry p (L-2)) (carry p (L-1))
      (by decide) (by decide) hc hb)
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [h3, hp2, hl3] at he3
  obtain ⟨hh2val, hp3, hh3val, hh4val⟩ :=
    growing_five_after_affine_six
      (p 3) (carry p (L-2)) (carry p (L-3)) (carry p (L-4))
      (ha.2.2.1 3 (by omega)) hc hd hf
      (high_transition p L 3 ha (by omega)) he3.symm
  have hp2val : p 2 = 15 := by
    simpa only [hh2val, Nat.reduceMul, Nat.reduceAdd] using hp2
  have hl3val : carry p 3 = 1 := hl3.trans hh2val
  have hl4 : carry p 4 = 1 := by
    have ht := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
    rw [hp3, hl3val] at ht
    exact ht
  exact ⟨hp0, hp1, hp2val, hp3, hl1, hl2, hl3val, hl4,
    hb, hh2val, hh3val, hh4val⟩

/-- Three actual predecessor rows with both possible final clocks. -/
theorem actual196_nine_fourteen_ten_two_three_predecessor_profile
    (k W : Nat) (d : Nat → Nat)
    (hk : 3 ≤ k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 14)
    (h2 : columnSum d W 2 = 10) (h3 : columnSum d W 3 = 2) :
    ∃ a b c : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a W ∧
      Canonical (orbit 196 (k-2)) b W ∧
      Canonical (orbit 196 (k-3)) c L ∧
      Admissible W (columnSum a W) ∧
      Admissible W (columnSum b W) ∧
      Admissible L (columnSum c L) ∧ 4 ≤ L ∧
      carry (columnSum a W) W = 0 ∧
      carry (columnSum b W) W = 0 ∧
      nextWidth (columnSum a W) W = W ∧
      nextWidth (columnSum b W) W = W ∧
      nextWidth (columnSum c L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum b W) W i = columnSum a W i) ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum c L) L i = columnSum b W i) ∧
      [(columnSum a W) 0, (columnSum a W) 1, (columnSum a W) 2, (columnSum a W) 3] = [4, 17, 4, 11] ∧
      [carry (columnSum a W) 0, carry (columnSum a W) 1, carry (columnSum a W) 2, carry (columnSum a W) 3, carry (columnSum a W) 4] = [0, 0, 1, 0, 1] ∧
      [carry (columnSum a W) W, carry (columnSum a W) (W-1), carry (columnSum a W) (W-2), carry (columnSum a W) (W-3), carry (columnSum a W) (W-4)] = [0, 1, 0, 1, 0] ∧
      [(columnSum b W) 0, (columnSum b W) 1, (columnSum b W) 2, (columnSum b W) 3] = [2, 8, 12, 5] ∧
      [carry (columnSum b W) 0, carry (columnSum b W) 1, carry (columnSum b W) 2, carry (columnSum b W) 3, carry (columnSum b W) 4] = [0, 0, 0, 1, 0] ∧
      [carry (columnSum b W) W, carry (columnSum b W) (W-1), carry (columnSum b W) (W-2), carry (columnSum b W) (W-3), carry (columnSum b W) (W-4)] = [0, 0, 1, 0, 0] ∧
      ((carry (columnSum c L) L = 0 ∧ L = W ∧
        [(columnSum c L) 0, (columnSum c L) 1, (columnSum c L) 2, (columnSum c L) 3] = [1, 4, 6, 2] ∧
        [carry (columnSum c L) 0, carry (columnSum c L) 1, carry (columnSum c L) 2, carry (columnSum c L) 3, carry (columnSum c L) 4] = [0, 0, 0, 0, 0] ∧
        [carry (columnSum c L) L, carry (columnSum c L) (L-1), carry (columnSum c L) (L-2), carry (columnSum c L) (L-3), carry (columnSum c L) (L-4)] = [0, 0, 0, 0, 1]) ∨
       (carry (columnSum c L) L = 1 ∧ L+1 = W ∧
        ∃ z : Nat, z ≤ 1 ∧ z = carry (columnSum c L) (L-1) ∧
          [(columnSum c L) 0, (columnSum c L) 1, (columnSum c L) 2, (columnSum c L) 3] = [11, 6+9*z, 15, 9] ∧
          [carry (columnSum c L) 0, carry (columnSum c L) 1, carry (columnSum c L) 2, carry (columnSum c L) 3, carry (columnSum c L) 4] = [0, 1, z, 1, 1] ∧
          [carry (columnSum c L) L, carry (columnSum c L) (L-1), carry (columnSum c L) (L-2), carry (columnSum c L) (L-3), carry (columnSum c L) (L-4)] = [1, z, 1, 0, 0])) := by
  obtain ⟨a, LA, hprevA, haA, _hLA, hstepA, heA, hcasesA⟩ :=
    ReturnedNineFourteenIncomingProfile.actual196_returned_nine_fourteen_incoming_profile
      k W 1 0 d (by omega) hc hW (by decide) (by decide) h0 h1
      (by simpa only [Nat.reduceMul, Nat.reduceAdd] using h2)
      (by simpa only [Nat.reduceMul, Nat.reduceAdd] using h3)
  rcases hcasesA with ⟨hngA, hwidthA, hApref, hAlow, hAhigh⟩ | hAgrow
  · subst LA
    have hApref' :
        [(columnSum a W) 0, (columnSum a W) 1, (columnSum a W) 2, (columnSum a W) 3] =
          [4, 17, 4, 11] := by
      simpa only [Nat.reduceMul, Nat.reduceAdd] using hApref
    have ha0 := (List.cons.inj hApref').1
    have ha1 := (List.cons.inj (List.cons.inj hApref').2).1
    have ha2 := (List.cons.inj (List.cons.inj (List.cons.inj hApref').2).2).1
    have ha3 := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hApref').2).2).2).1
    obtain ⟨b, LB, hprevB, haB, hLB, hstepB, heB⟩ :=
      actual_predecessor (k-1) W a (by omega) hprevA hW
    have hbOut0 : nextColumns (columnSum b LB) LB 0 = 4 :=
      (heB 0 (by omega)).trans ha0
    have hbOut1 : nextColumns (columnSum b LB) LB 1 = 17 :=
      (heB 1 (by omega)).trans ha1
    have hbOut2 : nextColumns (columnSum b LB) LB 2 = 4 :=
      (heB 2 (by omega)).trans ha2
    have hbOut3 : nextColumns (columnSum b LB) LB 3 = 11 :=
      (heB 3 (by omega)).trans ha3
    have hngB : carry (columnSum b LB) LB = 0 := by
      by_cases hng : carry (columnSum b LB) LB = 0
      · exact hng
      · have hbound := carry_bounded (columnSum b LB) LB haB.2.2.1 LB (Nat.le_refl LB)
        have hg : carry (columnSum b LB) LB = 1 := by omega
        exact False.elim
          (growing_four_seventeen_impossible (columnSum b LB) LB haB hLB hg hbOut0 hbOut1)
    obtain ⟨hb0, hb1, hb2, hb3, hbl1, hbl2, hbl3, hbl4, hbh1, hbh2, hbh3, hbh4⟩ :=
      nongrowing_four_seventeen_four_eleven (columnSum b LB) LB haB hLB hngB
        hbOut0 hbOut1 hbOut2 hbOut3
    have hwidthB : LB = W := by
      simpa only [nextWidth, if_pos hngB] using hstepB
    subst LB
    have htime2 : k-1-1 = k-2 := by omega
    rw [htime2] at hprevB
    have hbl0 : carry (columnSum b W) 0 = 0 := rfl
    have hBpref :
        [(columnSum b W) 0, (columnSum b W) 1, (columnSum b W) 2, (columnSum b W) 3] =
          [2, 8, 12, 5] := by
      simp only [hb0, hb1, hb2, hb3]
    have hBlow :
        [carry (columnSum b W) 0, carry (columnSum b W) 1, carry (columnSum b W) 2, carry (columnSum b W) 3, carry (columnSum b W) 4] =
          [0, 0, 0, 1, 0] := by
      simp only [hbl0, hbl1, hbl2, hbl3, hbl4]
    have hBhigh :
        [carry (columnSum b W) W, carry (columnSum b W) (W-1), carry (columnSum b W) (W-2), carry (columnSum b W) (W-3), carry (columnSum b W) (W-4)] =
          [0, 0, 1, 0, 0] := by
      simp only [hngB, hbh1, hbh2, hbh3, hbh4]
    obtain ⟨c, L, hprevC, haC, hL, hstepC, heC⟩ :=
      actual_predecessor (k-2) W b (by omega) hprevB hW
    have htime3 : k-2-1 = k-3 := by omega
    rw [htime3] at hprevC
    have hcOut0 : nextColumns (columnSum c L) L 0 = 2 :=
      (heC 0 (by omega)).trans hb0
    have hcOut1 : nextColumns (columnSum c L) L 1 = 8 :=
      (heC 1 (by omega)).trans hb1
    have hcOut2 : nextColumns (columnSum c L) L 2 = 12 :=
      (heC 2 (by omega)).trans hb2
    have hcOut3 : nextColumns (columnSum c L) L 3 = 5 :=
      (heC 3 (by omega)).trans hb3
    refine ⟨a, b, c, L, hprevA, hprevB, hprevC, haA, haB, haC, hL,
      hngA, hngB, hstepA, hstepB, hstepC, heA, heB, heC,
      hApref', hAlow, hAhigh, hBpref, hBlow, hBhigh, ?_⟩
    by_cases hngC : carry (columnSum c L) L = 0
    · have hwidthC : L = W := by
        simpa only [nextWidth, if_pos hngC] using hstepC
      obtain ⟨hc0, hc1, hc2, hc3, hcl1, hcl2, hcl3, hcl4, hch1, hch2, hch3, hch4⟩ :=
        nongrowing_two_eight_twelve_five (columnSum c L) L haC hL hngC
          hcOut0 hcOut1 hcOut2 hcOut3
      have hcl0 : carry (columnSum c L) 0 = 0 := rfl
      refine Or.inl ⟨hngC, hwidthC, ?_, ?_, ?_⟩
      · simp only [hc0, hc1, hc2, hc3]
      · simp only [hcl0, hcl1, hcl2, hcl3, hcl4]
      · simp only [hngC, hch1, hch2, hch3, hch4]
    · have hbound := carry_bounded (columnSum c L) L haC.2.2.1 L (Nat.le_refl L)
      have hgC : carry (columnSum c L) L = 1 := by omega
      have hwidthC : L+1 = W := by
        simpa only [nextWidth, if_neg hngC] using hstepC
      obtain ⟨hc0, hc1, hc2, hc3, hcl1, hcl2, hcl3, hcl4, hz, hch2, hch3, hch4⟩ :=
        growing_two_eight_twelve_five (columnSum c L) L haC hL hgC
          hcOut0 hcOut1 hcOut2 hcOut3
      have hcl0 : carry (columnSum c L) 0 = 0 := rfl
      refine Or.inr ⟨hgC, hwidthC, carry (columnSum c L) (L-1), hz, rfl, ?_, ?_, ?_⟩
      · simp only [hc0, hc1, hc2, hc3]
      · simp only [hcl0, hcl1, hcl2, hcl3, hcl4]
      · simp only [hgC, hch2, hch3, hch4]
  · rcases hAgrow with ⟨_hgA, _hwidthA, _hv, hfalse, _hprofile⟩
    omega

#print axioms P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile.actual196_nine_fourteen_ten_two_three_predecessor_profile

end P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile
