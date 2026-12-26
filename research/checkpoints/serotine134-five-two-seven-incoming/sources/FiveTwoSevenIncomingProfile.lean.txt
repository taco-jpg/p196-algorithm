import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

namespace P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile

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

private theorem ng_0_0_5
    (x a b : Nat) (h : NgCell x 0 0 5 a b) :
    x = 2 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_1_2
    (x a b : Nat) (h : NgCell x 0 1 2 a b) :
    x = 11 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_1_0_7
    (x a b : Nat) (h : NgCell x 1 0 7 a b) :
    x = 3 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_selected_tail
    (x a b r : Nat) (hr : r = 10 ∨ r = 9 ∨ r = 14)
    (h : NgCell x 0 0 r a b) :
    a = 0 ∧
      ((r = 10 ∧ x = 5 ∧ b = 0) ∨
       (r = 9 ∧ x = 4 ∧ b = 1) ∨
       (r = 14 ∧ x = 7 ∧ b = 0)) := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have ha0 : a = 0 := by omega
  refine ⟨ha0, ?_⟩
  rcases hr with hr | hr | hr
  · exact Or.inl ⟨hr, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨hr, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨hr, by omega, by omega⟩)

private theorem incoming_profile
    (p : Nat → Nat) (L r : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hr : r = 10 ∨ r = 9 ∨ r = 14)
    (h0 : nextColumns p L 0 = 5) (h1 : nextColumns p L 1 = 2)
    (h2 : nextColumns p L 2 = 7) (h3 : nextColumns p L 3 = r) :
    carry p L = 0 ∧
    ∃ z h : Nat, h ≤ 1 ∧
      [p 0, p 1, p 2, p 3] = [2, 11, 3, z] ∧
      [carry p 0, carry p 1, carry p 2, carry p 3, carry p 4] =
        [0, 0, 1, 0, 0] ∧
      [carry p L, carry p (L-1), carry p (L-2), carry p (L-3),
        carry p (L-4)] = [0, 1, 0, 0, h] ∧
      ((r = 10 ∧ z = 5 ∧ h = 0) ∨
       (r = 9 ∧ z = 4 ∧ h = 1) ∨
       (r = 14 ∧ z = 7 ∧ h = 0)) := by
  have hng : carry p L = 0 := by
    by_cases hz : carry p L = 0
    · exact hz
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact False.elim
        (P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth.growing_five_two_impossible
          p L ha (by omega) hg h0 h1)
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0, hl1, hh1⟩ := ng_0_0_5
    (p 0) (carry p 1) (carry p (L-1))
    (ng_cell p L 0 0 0 5 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1, hl2, hh2⟩ := ng_0_1_2
    (p 1) (carry p 2) (carry p (L-2))
    (ng_cell p L 1 0 1 2 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2, hl3, hh3⟩ := ng_1_0_7
    (p 2) (carry p 3) (carry p (L-3))
    (ng_cell p L 2 1 0 7 ha (by omega) hng hl2 hh2 h2)
  obtain ⟨hl4, hcases⟩ := ng_0_0_selected_tail
    (p 3) (carry p 4) (carry p (L-4)) r hr
    (ng_cell p L 3 0 0 r ha (by omega) hng hl3 hh3 h3)
  exact ⟨hng, p 3, carry p (L-4),
    carry_bounded p L ha.2.2.1 (L-4) (Nat.sub_le L 4),
    by simp only [hp0, hp1, hp2],
    by simp only [hl0, hl1, hl2, hl3, hl4],
    by simp only [hng, hh1, hh2, hh3], hcases⟩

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

/-- The SAME actual predecessor has an exact nongrowing profile for each selected fourth column. -/
theorem actual196_five_two_seven_incoming_profile
    (k W r : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hr : r = 10 ∨ r = 9 ∨ r = 14)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7) (h3 : columnSum d W 3 = r) :
    ∃ a : Nat → Nat, ∃ z h : Nat,
      Canonical (orbit 196 (k-1)) a W ∧
      Admissible W (columnSum a W) ∧
      carry (columnSum a W) W = 0 ∧
      nextWidth (columnSum a W) W = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a W) W i = columnSum d W i) ∧
      h ≤ 1 ∧
      [(columnSum a W) 0, (columnSum a W) 1,
        (columnSum a W) 2, (columnSum a W) 3] = [2, 11, 3, z] ∧
      [carry (columnSum a W) 0, carry (columnSum a W) 1,
        carry (columnSum a W) 2, carry (columnSum a W) 3,
        carry (columnSum a W) 4] = [0, 0, 1, 0, 0] ∧
      [carry (columnSum a W) W, carry (columnSum a W) (W-1),
        carry (columnSum a W) (W-2), carry (columnSum a W) (W-3),
        carry (columnSum a W) (W-4)] = [0, 1, 0, 0, h] ∧
      ((r = 10 ∧ z = 5 ∧ h = 0) ∨
       (r = 9 ∧ z = 4 ∧ h = 1) ∨
       (r = 14 ∧ z = 7 ∧ h = 0)) := by
  obtain ⟨a, L, hprev, ha, hL, hstep, he⟩ :=
    actual_predecessor k W d hk hc hW
  have ht0 : nextColumns (columnSum a L) L 0 = 5 :=
    (he 0 (by omega)).trans h0
  have ht1 : nextColumns (columnSum a L) L 1 = 2 :=
    (he 1 (by omega)).trans h1
  have ht2 : nextColumns (columnSum a L) L 2 = 7 :=
    (he 2 (by omega)).trans h2
  have ht3 : nextColumns (columnSum a L) L 3 = r :=
    (he 3 (by omega)).trans h3
  obtain ⟨hng, z, h, hh, hp, hl, hu, hcases⟩ :=
    incoming_profile (columnSum a L) L r ha hL hr ht0 ht1 ht2 ht3
  have hwidth : L = W := by
    simpa only [nextWidth, if_pos hng] using hstep
  subst L
  exact ⟨a, z, h, hprev, ha, hng, hstep, he, hh, hp, hl, hu, hcases⟩

#check P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile
#print axioms P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile

end P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile
