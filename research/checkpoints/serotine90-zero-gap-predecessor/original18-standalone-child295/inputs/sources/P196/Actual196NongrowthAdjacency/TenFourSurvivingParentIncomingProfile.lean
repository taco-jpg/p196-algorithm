import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Necessary one-edge profiles for the SAME actual196 canonical row.
All surviving clocks, columns, and low/reflected carry cuts are retained.
This is a necessary profile only; no occurrence or realizability is asserted. -/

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

private theorem ng_0_0_4
    (x a b : Nat) (h : NgCell x 0 0 4 a b) :
    x = 2 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_6
    (x a b : Nat) (h : NgCell x 0 0 6 a b) :
    x = 3 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_0
    (x a b : Nat) (h : NgCell x 0 0 0 a b) :
    x = 0 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_15
    (x a b : Nat) (h : NgCell x 0 0 15 a b) :
    x = 7 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_0
    (x a b : Nat) (h : NgCell x 0 1 0 a b) :
    x = 10 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_9
    (x a b : Nat) (h : NgCell x 0 1 9 a b) :
    x = 9 + 5*a ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem growing_ten_four_second
    (x b : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1)
    (_hback : 1 = (x+b)/10) (_hout : x%10 = 4) :
    x = 14 := by
  omega

private theorem growing_ten_four_third
    (x b c v : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hv : v ≤ 1) (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (14+b)%10 = 6+9*v) :
    v = 0 ∧ ((x = 1 ∧ b = 0) ∨ (x = 10 ∧ b = 1)) := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 4 = 6+9*v at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 4 = 6+9*v at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 5 = 6+9*v at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 5 = 6+9*v at _hout
    omega

private theorem one_delay_positive
    (b : Nat) (hb : b ≤ 1) : 0 < (1+b)%10 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with rfl | rfl <;> decide

private theorem growing_zero_fourth
    (x b c : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hback : b = (x+c)/10)
    (_hout : (x+1)%10 + (10+b)%10 = 0) :
    x = 9 ∧ b = 0 ∧ c = 0 := by
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · change 0 = x/10 at _hback
    change (x+1)%10 + 0 = 0 at _hout
    omega
  · change 0 = (x+1)/10 at _hback
    change (x+1)%10 + 0 = 0 at _hout
    omega
  · change 1 = x/10 at _hback
    change (x+1)%10 + 1 = 0 at _hout
    omega
  · change 1 = (x+1)/10 at _hback
    change (x+1)%10 + 1 = 0 at _hout
    omega

private theorem nongrowing_parent_profile
    (p : Nat → Nat) (L v w : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L) (hng : carry p L = 0)
    (hv : v ≤ 1) (hw : w ≤ 1) (hwv : w ≤ v)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 6+9*v)
    (h3 : nextColumns p L 3 = 9*w) :
    [p 0, p 1] = [5, 2] ∧
      ((v = 0 ∧ w = 0 ∧ p 2 = 3 ∧ p 3 = 0 ∧
          [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] = [0, 0, 0, 0, 0] ∧
          [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] = [0, 0, 0, 0, 0]) ∨
        (v = 1 ∧ w = 0 ∧ p 2 = 7 ∧ p 3 = 10 ∧
          [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] = [0, 0, 0, 0, 1] ∧
          [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] = [0, 0, 0, 1, 0]) ∨
        (v = 1 ∧ w = 1 ∧ ∃ b : Nat, b ≤ 1 ∧
          p 2 = 7 ∧ p 3 = 9 + 5*b ∧
          [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] = [0, 0, 0, 0, b] ∧
          [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] = [0, 0, 0, 1, 1])) := by
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by
    simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_10
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 10 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_0_4
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 0 4 ha (by omega) hng hl1 hh1 h1)
  refine ⟨by simp only [hp0, hp1], ?_⟩
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hvCases with hv0 | hv1
  · have hw0 : w = 0 := by omega
    have ht2 : nextColumns p L 2 = 6 := by
      simpa only [hv0] using h2
    have ht3 : nextColumns p L 3 = 0 := by
      simpa only [hw0] using h3
    obtain ⟨hp2, hl3, hh3⟩ := ng_0_0_6
      (p 2) (carry p 3) (carry p (L-3))
      (ng_cell p L 2 0 0 6 ha (by omega) hng hl2 hh2 ht2)
    obtain ⟨hp3, hl4, hh4⟩ := ng_0_0_0
      (p 3) (carry p 4) (carry p (L-4))
      (ng_cell p L 3 0 0 0 ha (by omega) hng hl3 hh3 ht3)
    exact Or.inl ⟨hv0, hw0, hp2, hp3,
      by simp only [hl0, hl1, hl2, hl3, hl4],
      by simp only [hng, hh1, hh2, hh3, hh4]⟩
  · have ht2 : nextColumns p L 2 = 15 := by
      simpa only [hv1] using h2
    obtain ⟨hp2, hl3, hh3⟩ := ng_0_0_15
      (p 2) (carry p 3) (carry p (L-3))
      (ng_cell p L 2 0 0 15 ha (by omega) hng hl2 hh2 ht2)
    have hwCases : w = 0 ∨ w = 1 := by omega
    rcases hwCases with hw0 | hw1
    · have ht3 : nextColumns p L 3 = 0 := by
        simpa only [hw0] using h3
      obtain ⟨hp3, hl4, hh4⟩ := ng_0_1_0
        (p 3) (carry p 4) (carry p (L-4))
        (ng_cell p L 3 0 1 0 ha (by omega) hng hl3 hh3 ht3)
      exact Or.inr (Or.inl ⟨hv1, hw0, hp2, hp3,
        by simp only [hl0, hl1, hl2, hl3, hl4],
        by simp only [hng, hh1, hh2, hh3, hh4]⟩)
    · have ht3 : nextColumns p L 3 = 9 := by
        simpa only [hw1] using h3
      obtain ⟨hp3, hh4⟩ := ng_0_1_9
        (p 3) (carry p 4) (carry p (L-4))
        (ng_cell p L 3 0 1 9 ha (by omega) hng hl3 hh3 ht3)
      exact Or.inr (Or.inr ⟨hv1, hw1, carry p 4,
        carry_bounded p L ha.2.2.1 4 hL, hp2, hp3,
        by simp only [hl0, hl1, hl2, hl3],
        by simp only [hng, hh1, hh2, hh3, hh4]⟩)

private theorem growing_parent_profile
    (p : Nat → Nat) (L v w : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L) (hg : carry p L = 1)
    (hv : v ≤ 1) (hwv : w ≤ v)
    (h0 : nextColumns p L 0 = 10)
    (h1 : nextColumns p L 1 = 4)
    (h2 : nextColumns p L 2 = 6+9*v)
    (h3 : nextColumns p L 3 = 9*w) :
    v = 0 ∧ w = 0 ∧ [p 0, p 1, p 2, p 3] = [9, 14, 10, 9] ∧
      [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] = [0, 0, 1, 1, 1] ∧
      [carry p L, carry p (L-1), carry p (L-2), carry p (L-3), carry p (L-4)] = [1, 1, 1, 0, 0] := by
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨hp0, hl1, hh1⟩ := growing_head_ten
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 10 ha hg h0)
  have hb2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hb3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hb4 := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have ht1 := high_transition p L 1 ha (by omega)
  rw [hh1] at ht1
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hl1, hh1] at he1
  have hp1 : p 1 = 14 := growing_ten_four_second
    (p 1) (carry p (L-2)) (ha.2.2.1 1 (by omega)) hb2 ht1
    (by simpa only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using he1.symm)
  have hl2 : carry p 2 = 1 := by
    have ht := (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).1
    simpa only [hp1, hl1] using ht
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2, hp1, hl2] at he2
  obtain ⟨hv0, hp2Cases⟩ := growing_ten_four_third
    (p 2) (carry p (L-2)) (carry p (L-3)) v
    (ha.2.2.1 2 (by omega)) hb2 hb3 hv
    (high_transition p L 2 ha (by omega)) he2.symm
  have hw0 : w = 0 := by omega
  have ht3 : nextColumns p L 3 = 0 := by
    simpa only [hw0] using h3
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [ht3] at he3
  rcases hp2Cases with ⟨hp21, _hh20⟩ | ⟨hp2, hh2⟩
  · have hpos := one_delay_positive (carry p (L-3)) hb3
    rw [hp21] at he3
    omega
  · have hl3 : carry p 3 = 1 := by
      have ht := (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).1
      simpa only [hp2, hl2] using ht
    have hout : (p 3+1)%10 + (10+carry p (L-3))%10 = 0 := by
      simpa only [hp2, hl3] using he3.symm
    obtain ⟨hp3, hh3, hh4⟩ := growing_zero_fourth
      (p 3) (carry p (L-3)) (carry p (L-4))
      (ha.2.2.1 3 (by omega)) hb3 hb4
      (high_transition p L 3 ha (by omega)) hout
    have hl4 : carry p 4 = 1 := by
      have ht := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).1
      simpa only [hp3, hl3] using ht
    exact ⟨hv0, hw0, by simp only [hp0, hp1, hp2, hp3],
      by simp only [hl0, hl1, hl2, hl3, hl4],
      by simp only [hg, hh1, hh2, hh3, hh4]⟩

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

/-- The actual predecessor of a surviving ten-four row has one of the exact profiles below. -/
theorem actual196_ten_four_surviving_parent_incoming_profile
    (k W v w : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hv : v ≤ 1) (hw : w ≤ 1) (hwv : w ≤ v)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 6+9*v)
    (h3 : columnSum d W 3 = 9*w) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      ((v = 0 ∧ w = 0 ∧ carry (columnSum a L) L = 1 ∧ L+1 = W ∧
        [(columnSum a L) 0, (columnSum a L) 1, (columnSum a L) 2, (columnSum a L) 3] = [9, 14, 10, 9] ∧
        [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 0, 1, 1, 1] ∧
        [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [1, 1, 1, 0, 0]) ∨
      (carry (columnSum a L) L = 0 ∧ L = W ∧ [(columnSum a L) 0, (columnSum a L) 1] = [5, 2] ∧
        ((v = 0 ∧ w = 0 ∧ (columnSum a L) 2 = 3 ∧ (columnSum a L) 3 = 0 ∧
          [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 0, 0, 0, 0] ∧
          [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [0, 0, 0, 0, 0]) ∨
        (v = 1 ∧ w = 0 ∧ (columnSum a L) 2 = 7 ∧ (columnSum a L) 3 = 10 ∧
          [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 0, 0, 0, 1] ∧
          [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [0, 0, 0, 1, 0]) ∨
        (v = 1 ∧ w = 1 ∧ ∃ b : Nat, b ≤ 1 ∧
          (columnSum a L) 2 = 7 ∧ (columnSum a L) 3 = 9 + 5*b ∧
          [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 0, 0, 0, b] ∧
          [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [0, 0, 0, 1, 1])))) := by
  obtain ⟨a, L, hprev, ha, hL, hstep, he⟩ :=
    actual_predecessor k W d hk hc hW
  have ht0 : nextColumns (columnSum a L) L 0 = 10 :=
    (he 0 (by omega)).trans h0
  have ht1 : nextColumns (columnSum a L) L 1 = 4 :=
    (he 1 (by omega)).trans h1
  have ht2 : nextColumns (columnSum a L) L 2 = 6+9*v :=
    (he 2 (by omega)).trans h2
  have ht3 : nextColumns (columnSum a L) L 3 = 9*w :=
    (he 3 (by omega)).trans h3
  refine ⟨a, L, hprev, ha, hL, hstep, he, ?_⟩
  by_cases hng : carry (columnSum a L) L = 0
  · have hwidth : L = W := by
      simpa only [nextWidth, if_pos hng] using hstep
    obtain ⟨hp01, hcases⟩ := nongrowing_parent_profile
      (columnSum a L) L v w ha hL hng hv hw hwv ht0 ht1 ht2 ht3
    exact Or.inr ⟨hng, hwidth, hp01, hcases⟩
  · have hb := carry_bounded (columnSum a L) L ha.2.2.1 L (Nat.le_refl L)
    have hg : carry (columnSum a L) L = 1 := by omega
    have hwidth : L+1 = W := by
      simpa only [nextWidth, if_neg hng] using hstep
    obtain ⟨hv0, hw0, hp, hl, hh⟩ := growing_parent_profile
      (columnSum a L) L v w ha hL hg hv hwv ht0 ht1 ht2 ht3
    exact Or.inl ⟨hv0, hw0, hg, hwidth, hp, hl, hh⟩

#print axioms P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile.actual196_ten_four_surviving_parent_incoming_profile

end P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile
