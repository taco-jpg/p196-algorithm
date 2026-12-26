import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.EighteenEighteenAffineIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Incoming continuation of the retained [18,18,2+f+9v] arm.
The same canonical predecessor is nongrowing, with prefix [9,9,1+4v+fv].
All widths, whole-column joins and both carry cuts are retained.
Native verification is pending. No occurrence or global exclusion is asserted. -/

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

private theorem ng_eighteen
    (x a z : Nat) (h : NgCell x 0 0 18 a z) :
    x = 9 ∧ a = 0 ∧ z = 0 := by
  rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩
  omega

private theorem growing_eighteen_impossible
    (p : Nat → Nat) (L : Nat) (hL : 0 < L)
    (hg : carry p L = 1) (h0 : nextColumns p L 0 = 18) : False := by
  have he := next_column_overflow_outer p L hL hg
  rw [h0] at he
  simp only [carry, Nat.add_zero] at he
  omega

private theorem ng_eighteen_affine_third
    (x a z f v : Nat) (hf : f ≤ 1) (hv : v ≤ 1)
    (h : NgCell x 0 0 (2+f+9*v) a z) :
    x = 1+4*v+f*v ∧ a = 0 ∧ z+2*f*v = f+v := by
  rcases h with ⟨_hx, _ha, _hz, _hl, _hh, _he⟩
  have hfCases : f = 0 ∨ f = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hfCases with rfl | rfl <;> rcases hvCases with rfl | rfl <;>
    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub] at * <;> omega

theorem admissible_eighteen_eighteen_affine_incoming
    (p : Nat → Nat) (L f v : Nat)
    (ha : Admissible L p) (hL : 3 ≤ L) (hf : f ≤ 1) (hv : v ≤ 1)
    (h0 : nextColumns p L 0 = 18) (h1 : nextColumns p L 1 = 18)
    (h2 : nextColumns p L 2 = 2+f+9*v) :
    carry p L = 0 ∧
    ∃ z : Nat, z ≤ 1 ∧ z+2*f*v = f+v ∧
      [p 0,p 1,p 2] = [9,9,1+4*v+f*v] ∧
      [carry p 0,carry p 1,carry p 2,carry p 3] = [0,0,0,0] ∧
      [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)] = [0,0,0,z] := by
  have hng : carry p L = 0 := by
    by_cases hzero : carry p L = 0
    · exact hzero
    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry p L = 1 := by omega
      exact False.elim (growing_eighteen_impossible p L ha.1 hg h0)
  have hl0 : carry p 0 = 0 := rfl
  have hh0 : carry p (L-0) = 0 := by simpa only [Nat.sub_zero] using hng
  obtain ⟨hp0,hl1,hh1⟩ := ng_eighteen _ _ _
    (ng_cell p L 0 0 0 18 ha (by omega) hng hl0 hh0 h0)
  obtain ⟨hp1,hl2,hh2⟩ := ng_eighteen _ _ _
    (ng_cell p L 1 0 0 18 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨hp2,hl3,hz⟩ := ng_eighteen_affine_third _ _ _ f v hf hv
    (ng_cell p L 2 0 0 (2+f+9*v) ha (by omega) hng hl2 hh2 h2)
  exact ⟨hng,carry p (L-3),
    carry_bounded p L ha.2.2.1 (L-3) (Nat.sub_le L 3),hz,
    by simp only [hp0,hp1,hp2],
    by simp only [hl0,hl1,hl2,hl3],
    by simp only [hng,hh1,hh2]⟩

theorem actual196_eighteen_eighteen_affine_incoming_profile
    (k W f v : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)
    (hf : f ≤ 1) (hv : v ≤ 1)
    (h0 : columnSum d W 0 = 18) (h1 : columnSum d W 1 = 18)
    (h2 : columnSum d W 2 = 2+f+9*v) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      carry (columnSum a L) L = 0 ∧ L = W ∧
      ∃ z : Nat, z ≤ 1 ∧ z+2*f*v = f+v ∧
        [(columnSum a L) 0,(columnSum a L) 1,(columnSum a L) 2] = [9,9,1+4*v+f*v] ∧
        [carry (columnSum a L) 0,carry (columnSum a L) 1,
         carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,0,0,0] ∧
        [carry (columnSum a L) L,carry (columnSum a L) (L-1),
         carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [0,0,0,z] := by
  have hW5 : 5 ≤ W := by
    by_cases hfour : W = 4
    · have hs := columnSum_symmetric d W 1 (by omega)
      have hi : W-1-1 = 2 := by omega
      rw [hi,h1,h2] at hs
      omega
    · omega
  obtain ⟨a,L,hprev,ha,hL,hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW5
  obtain ⟨hng,z,hz,hrelation,hp,hl,hh⟩ :=
    admissible_eighteen_eighteen_affine_incoming
      (columnSum a L) L f v ha (by omega) hf hv
      ((hcols 0 (by omega)).trans h0)
      ((hcols 1 (by omega)).trans h1)
      ((hcols 2 (by omega)).trans h2)
  have hLN : L = W := by
    simpa only [nextWidth,if_pos hng] using hwidth
  exact ⟨a,L,hprev,ha,hL,hwidth,hcols,hng,hLN,z,hz,hrelation,hp,hl,hh⟩

#print axioms P196.Actual196NongrowthAdjacency.EighteenEighteenAffineIncomingProfile.admissible_eighteen_eighteen_affine_incoming
#print axioms P196.Actual196NongrowthAdjacency.EighteenEighteenAffineIncomingProfile.actual196_eighteen_eighteen_affine_incoming_profile

end P196.Actual196NongrowthAdjacency.EighteenEighteenAffineIncomingProfile
