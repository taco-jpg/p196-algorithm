import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.FourteenThreeEightAffineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Nongrowing incoming continuation of the SAME [14,3+9z,8+9t] row.
The actual canonical predecessor, exact width and complete column join are retained.
This is a necessary profile, with no occurrence or global exclusion claim.
Source-only; native verification is pending. -/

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

private theorem growing_outer_at_most_ten
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) : nextColumns p L 0 ≤ 10 := by
  have he := next_column_overflow_outer p L ha.1 hg
  have ht : carry p 1 = p 0 / 10 := by
    simp only [carry, Nat.add_zero]
  omega

private theorem ng_fourteen
    (x a b : Nat) (h : NgCell x 0 0 14 a b) :
    x = 7 ∧ a = 0 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_fourteen_affine_second
    (x a b z : Nat) (hz : z ≤ 1)
    (h : NgCell x 0 0 (3+9*z) a b) :
    x = 1+5*z ∧ a = 0 ∧ b = 1-z := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have hzCases : z = 0 ∨ z = 1 := by omega
  rcases hzCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub] at * <;> omega

private theorem ng_fourteen_affine_third
    (x a b z t : Nat) (hz : z ≤ 1) (ht : t ≤ 1)
    (h : NgCell x 0 (1-z) (8+9*t) a b) :
    x = 4+10*(1-z)+4*t ∧ a = 1-z ∧ b = t := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  have hzCases : z = 0 ∨ z = 1 := by omega
  have htCases : t = 0 ∨ t = 1 := by omega
  rcases hzCases with rfl | rfl <;> rcases htCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub] at * <;> omega

theorem admissible_fourteen_three_eight_affine_incoming
    (p : Nat → Nat) (L z t : Nat)
    (ha : Admissible L p) (hL : 3 ≤ L) (hz : z ≤ 1) (ht : t ≤ 1)
    (h0 : nextColumns p L 0 = 14)
    (h1 : nextColumns p L 1 = 3+9*z)
    (h2 : nextColumns p L 2 = 8+9*t) :
    carry p L = 0 ∧
      [p 0,p 1,p 2] = [7,1+5*z,4+10*(1-z)+4*t] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,1-z] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,0,1-z,t] := by
  have hng : carry p L = 0 := by
    by_cases hzero : carry p L = 0
    · exact hzero
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      have hbound := growing_outer_at_most_ten p L ha hg
      omega
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_fourteen _ _ _
    (ng_cell p L 0 0 0 14 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_fourteen_affine_second _ _ _ z hz
    (ng_cell p L 1 0 0 (3+9*z) ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hh3⟩ := ng_fourteen_affine_third _ _ _ z t hz ht
    (ng_cell p L 2 0 (1-z) (8+9*t) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,
    by simp only [hp0,hp1,hp2],
    by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2,hh3]⟩

theorem actual196_fourteen_three_eight_affine_incoming_profile
    (k W z t : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (hz : z ≤ 1) (ht : t ≤ 1)
    (h0 : columnSum d W 0 = 14)
    (h1 : columnSum d W 1 = 3+9*z)
    (h2 : columnSum d W 2 = 8+9*t) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      carry (columnSum a L) L = 0 ∧ L = W ∧
      [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2] =
        [7,1+5*z,4+10*(1-z)+4*t] ∧
      [carry (columnSum a L) 0,carry (columnSum a L) 1,
       carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,0,0,1-z] ∧
      [carry (columnSum a L) L,carry (columnSum a L) (L-1),
       carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [0,0,1-z,t] := by
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW5
  obtain ⟨hng,hp,hl,hh⟩ :=
    admissible_fourteen_three_eight_affine_incoming
      (columnSum a L) L z t ha (by omega) hz ht
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLN : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  exact ⟨a,L,hprev,ha,hL,hwidth,hcols,hng,hLN,hp,hl,hh⟩

#print axioms P196.Actual196NongrowthAdjacency.FourteenThreeEightAffineIncomingProfile.admissible_fourteen_three_eight_affine_incoming
#print axioms P196.Actual196NongrowthAdjacency.FourteenThreeEightAffineIncomingProfile.actual196_fourteen_three_eight_affine_incoming_profile

end P196.Actual196NongrowthAdjacency.FourteenThreeEightAffineIncomingProfile
