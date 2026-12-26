import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.TenFourSixZeroDeeperIncomingProfile

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Conditional deeper profiles for the [10,4,6,0] arm.
This checkpoint is source-only and has not been compiled.
The first incoming edge and the generic clock suppliers are not reproved here.
Every reflected cut is the carry of this SAME predecessor. -/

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

private theorem ng_0_0_5
    (x a b : Nat) (h : NgCell x 0 0 5 a b) :
    x = 2 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_2
    (x a b : Nat) (h : NgCell x 0 0 2 a b) :
    x = 1 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_1_0
    (x a b : Nat) (h : NgCell x 1 1 0 a b) :
    x = 9 ∧ a = 1 ∧ b = 1 := by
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
    carry_bounded p L ha.2.2.1 1 (Nat.succ_le_of_lt ha.1),
    carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1), ?_, ?_⟩
  · simpa only [hy] using he
  · simpa only [Nat.sub_zero, hg] using ht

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

private theorem ng_0_1_2
    (x a b : Nat) (h : NgCell x 0 1 2 a b) :
    x = 11 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_0_3
    (x a b : Nat) (h : NgCell x 1 0 3 a b) :
    x = 1 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_0
    (x a b : Nat) (h : NgCell x 0 0 0 a b) :
    x = 0 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_11
    (x a b : Nat) (h : NgCell x 0 0 11 a b) :
    x = 5 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_1
    (x a b : Nat) (h : NgCell x 0 1 1 a b) :
    x = 10 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem grow_five_after_ten
    (x a b c : Nat) (_hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hlow : a = (x+1)/10) (hback : b = (x+c)/10)
    (hout : (x+1)%10 + (10+b)%10 = 5) :
    x = 4+9*b ∧ a = b := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;> omega

private theorem grow_ten_after_affine_four
    (x a b c u : Nat) (_hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1) (hu : u ≤ 1)
    (hlow : a = (x+u)/10) (hback : b = (x+c)/10)
    (hout : (x+u)%10 + (4+9*u+b)%10 = 10) :
    x = 6+9*b ∧ a = b := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hu' : u = 0 ∨ u = 1 := by omega
  rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
    rcases hu' with rfl | rfl <;> omega

private theorem grow_nine_after_affine_six
    (x a b c u : Nat) (_hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1) (hu : u ≤ 1)
    (hlow : a = (x+u)/10) (hback : b = (x+c)/10)
    (hout : (x+u)%10 + (6+9*u+b)%10 = 9) :
    x = 3+9*b ∧ a = b := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hu' : u = 0 ∨ u = 1 := by omega
  rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
    rcases hu' with rfl | rfl <;> omega

theorem nongrowing_five_two_three_zero_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 2) (h2 : nextColumns p L 2 = 3) (h3 : nextColumns p L 3 = 0) :
    p 0 = 2 ∧
    p 1 = 11 ∧
    p 2 = 1 ∧
    p 3 = 0 ∧
    carry p 1 = 0 ∧
    carry p 2 = 1 ∧
    carry p 3 = 0 ∧
    carry p 4 = 0 ∧
    carry p (L-1) = 1 ∧
    carry p (L-2) = 0 ∧
    carry p (L-3) = 0 ∧
    carry p (L-4) = 0 := by
  obtain ⟨hp0, hc1, hh1⟩ := ng_0_0_5
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 5 ha (by omega) hng rfl hng h0)
  obtain ⟨hp1, hc2, hh2⟩ := ng_0_1_2
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 1 2 ha (by omega) hng hc1 hh1 h1)
  obtain ⟨hp2, hc3, hh3⟩ := ng_1_0_3
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 1 0 3 ha (by omega) hng hc2 hh2 h2)
  obtain ⟨hp3, hc4, hh4⟩ := ng_0_0_0
    (p 3) (carry p 4) (carry p (L-4))
    (ng_cell p L 3 0 0 0 ha (by omega) hng hc3 hh3 h3)
  exact ⟨hp0, hp1, hp2, hp3, hc1, hc2, hc3, hc4, hh1, hh2, hh3, hh4⟩

theorem nongrowing_two_eleven_one_zero_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hng : carry p L = 0)
    (h0 : nextColumns p L 0 = 2) (h1 : nextColumns p L 1 = 11) (h2 : nextColumns p L 2 = 1) (h3 : nextColumns p L 3 = 0) :
    p 0 = 1 ∧
    p 1 = 5 ∧
    p 2 = 10 ∧
    p 3 = 9 ∧
    carry p 1 = 0 ∧
    carry p 2 = 0 ∧
    carry p 3 = 1 ∧
    carry p 4 = 1 ∧
    carry p (L-1) = 0 ∧
    carry p (L-2) = 1 ∧
    carry p (L-3) = 1 ∧
    carry p (L-4) = 1 := by
  obtain ⟨hp0, hc1, hh1⟩ := ng_0_0_2
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 2 ha (by omega) hng rfl hng h0)
  obtain ⟨hp1, hc2, hh2⟩ := ng_0_0_11
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 0 11 ha (by omega) hng hc1 hh1 h1)
  obtain ⟨hp2, hc3, hh3⟩ := ng_0_1_1
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 0 1 1 ha (by omega) hng hc2 hh2 h2)
  obtain ⟨hp3, hc4, hh4⟩ := ng_1_1_0
    (p 3) (carry p 4) (carry p (L-4))
    (ng_cell p L 3 1 1 0 ha (by omega) hng hc3 hh3 h3)
  exact ⟨hp0, hp1, hp2, hp3, hc1, hc2, hc3, hc4, hh1, hh2, hh3, hh4⟩

theorem growing_one_five_ten_nine_profile
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (hg : carry p L = 1)
    (h0 : nextColumns p L 0 = 1) (h1 : nextColumns p L 1 = 5)
    (h2 : nextColumns p L 2 = 10) (h3 : nextColumns p L 3 = 9) :
    p 0 = 10 ∧ carry p 1 = 1 ∧
    p 1 = 4+9*carry p (L-1) ∧ carry p 2 = carry p (L-1) ∧
    p 2 = 6+9*carry p (L-2) ∧ carry p 3 = carry p (L-2) ∧
    p 3 = 3+9*carry p (L-3) ∧ carry p 4 = carry p (L-3) ∧
    carry p (L-1) ≤ 1 ∧ carry p (L-2) ≤ 1 ∧
    carry p (L-3) ≤ 1 ∧ carry p (L-4) ≤ 1 := by
  obtain ⟨hp0, hc1⟩ := growing_head_one
    (p 0) (carry p 1) (carry p (L-1)) (growing_head p L 1 ha hg h0)
  have hb1 := carry_bounded p L ha.2.2.1 (L-1) (Nat.sub_le L 1)
  have hb2 := carry_bounded p L ha.2.2.1 (L-2) (Nat.sub_le L 2)
  have hb3 := carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3)
  have hb4 := carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have he1 := growing_emission p L 1 ha (by decide) (by omega) hg
  change nextColumns p L 1 =
    (p 1 + carry p 1)%10 + (p 0 + carry p (L-1))%10 at he1
  rw [h1, hp0, hc1] at he1
  have hl1 : carry p 2 = (p 1 + 1)/10 := by
    change (p 1 + carry p 1)/10 = (p 1 + 1)/10
    rw [hc1]
  have hh1 := high_transition p L 1 ha (by omega)
  obtain ⟨hp1, hc2⟩ := grow_five_after_ten
    (p 1) (carry p 2) (carry p (L-1)) (carry p (L-2))
    (ha.2.2.1 1 (by omega)) hb1 hb2 hl1 hh1 he1.symm
  have he2 := growing_emission p L 2 ha (by decide) (by omega) hg
  change nextColumns p L 2 =
    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2
  rw [h2, hp1, hc2] at he2
  have hl2 : carry p 3 = (p 2 + carry p (L-1))/10 := by
    change (p 2 + carry p 2)/10 = (p 2 + carry p (L-1))/10
    rw [hc2]
  have hh2 := high_transition p L 2 ha (by omega)
  obtain ⟨hp2, hc3⟩ := grow_ten_after_affine_four
    (p 2) (carry p 3) (carry p (L-2)) (carry p (L-3)) (carry p (L-1))
    (ha.2.2.1 2 (by omega)) hb2 hb3 hb1 hl2 hh2 he2.symm
  have he3 := growing_emission p L 3 ha (by decide) (by omega) hg
  change nextColumns p L 3 =
    (p 3 + carry p 3)%10 + (p 2 + carry p (L-3))%10 at he3
  rw [h3, hp2, hc3] at he3
  have hl3 : carry p 4 = (p 3 + carry p (L-2))/10 := by
    change (p 3 + carry p 3)/10 = (p 3 + carry p (L-2))/10
    rw [hc3]
  have hh3 := high_transition p L 3 ha (by omega)
  obtain ⟨hp3, hc4⟩ := grow_nine_after_affine_six
    (p 3) (carry p 4) (carry p (L-3)) (carry p (L-4)) (carry p (L-2))
    (ha.2.2.1 3 (by omega)) hb3 hb4 hb2 hl3 hh3 he3.symm
  exact ⟨hp0, hc1, hp1, hc2, hp2, hc3, hp3, hc4, hb1, hb2, hb3, hb4⟩

#print axioms P196.Actual196NongrowthAdjacency.TenFourSixZeroDeeperIncomingProfile.nongrowing_five_two_three_zero_profile
#print axioms P196.Actual196NongrowthAdjacency.TenFourSixZeroDeeperIncomingProfile.nongrowing_two_eleven_one_zero_profile
#print axioms P196.Actual196NongrowthAdjacency.TenFourSixZeroDeeperIncomingProfile.growing_one_five_ten_nine_profile

end P196.Actual196NongrowthAdjacency.TenFourSixZeroDeeperIncomingProfile
