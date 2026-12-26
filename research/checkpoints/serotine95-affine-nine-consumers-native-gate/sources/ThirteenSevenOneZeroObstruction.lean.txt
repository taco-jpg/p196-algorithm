import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.ThirteenSevenOneZeroObstruction
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Actual positive-time exclusion of the four-column prefix [13,7,1,0].
The six representation/carry helpers are copied exactly from prior reviewed
sources. Three new scalar implications preserve both carries. This removes
only the z=f=e=0 subcase of the surviving growing-b0 affine family once its
actual predecessor has positive time and width at least five. -/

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

private theorem growing_outer_at_most_ten
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p)
    (hg : carry p L = 1) : nextColumns p L 0 ≤ 10 := by
  have he := next_column_overflow_outer p L ha.1 hg
  have ht : carry p 1 = p 0 / 10 := by
    simp only [carry, Nat.add_zero]
  omega

private theorem ng_0_0_thirteen
    (x a b : Nat) (h : NgCell x 0 0 13 a b) :
    x = 6 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  exact ⟨by omega, by omega, by omega⟩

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

private theorem ng_0_1_seven
    (x a b : Nat) (h : NgCell x 0 1 7 a b) :
    x = 13 ∧ a = 1 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  exact ⟨by omega, by omega, by omega⟩

private theorem ng_1_1_one
    (x a b : Nat) (h : NgCell x 1 1 1 a b) :
    x = 10 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  exact ⟨by omega, by omega, by omega⟩

private theorem ng_1_0_zero_impossible
    (x a b : Nat) (h : NgCell x 1 0 0 a b) : False := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

theorem admissible_output_cannot_start_thirteen_seven_one_zero
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 4 ≤ L)
    (h0 : nextColumns p L 0 = 13) (h1 : nextColumns p L 1 = 7)
    (h2 : nextColumns p L 2 = 1) (h3 : nextColumns p L 3 = 0) : False := by
  have hng : carry p L = 0 := by
    by_cases hz : carry p L = 0
    · exact hz
    · have hg : carry p L = 1 := by
        have hbit := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)
        omega
      have hout := growing_outer_at_most_ten p L ha hg
      omega
  have hl0 : carry p 0 = 0 := rfl
  obtain ⟨_hp0, hl1, hh1⟩ := ng_0_0_thirteen _ _ _
    (ng_cell p L 0 0 0 13 ha (by omega) hng hl0
      (by simpa only [Nat.sub_zero] using hng) h0)
  obtain ⟨_hp1, hl2, hh2⟩ := ng_0_1_seven _ _ _
    (ng_cell p L 1 0 1 7 ha (by omega) hng hl1 hh1 h1)
  obtain ⟨_hp2, hl3, hh3⟩ := ng_1_1_one _ _ _
    (ng_cell p L 2 1 1 1 ha (by omega) hng hl2 hh2 h2)
  exact ng_1_0_zero_impossible _ _ _
    (ng_cell p L 3 1 0 0 ha (by omega) hng hl3 hh3 h3)

theorem actual196_thirteen_seven_one_zero_prefix_impossible
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 13) (h1 : columnSum d W 1 = 7)
    (h2 : columnSum d W 2 = 1) (h3 : columnSum d W 3 = 0) : False := by
  obtain ⟨a,L,_hprev,ha,hL,_hwidth,hcols⟩ :=
    actual_predecessor k W d hk hcanon hW
  exact admissible_output_cannot_start_thirteen_seven_one_zero
    (columnSum a L) L ha hL
    ((hcols 0 (by omega)).trans h0)
    ((hcols 1 (by omega)).trans h1)
    ((hcols 2 (by omega)).trans h2)
    ((hcols 3 (by omega)).trans h3)

#print axioms P196.Actual196NongrowthAdjacency.ThirteenSevenOneZeroObstruction.admissible_output_cannot_start_thirteen_seven_one_zero
#print axioms P196.Actual196NongrowthAdjacency.ThirteenSevenOneZeroObstruction.actual196_thirteen_seven_one_zero_prefix_impossible
end P196.Actual196NongrowthAdjacency.ThirteenSevenOneZeroObstruction
