import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.ThirteenEighteenIncomingObstruction
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Necessary two-column exclusion for the actual decimal orbit.
Five donor declarations are copied exactly. Only the head-thirteen scalar,
the two-column composition, and its canonical attachment are new.
The earlier predecessor construction is adapted from width5/4 to width3/2.
This excludes the growing b=1 arm of the FourElevenThirteen cover once its
predecessor time is positive; no other arm or occurrence is asserted. -/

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

private theorem actual_predecessor_three
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 3 ≤ W) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 2 ≤ L ∧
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
    have hL : 2 ≤ L := by omega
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
  have ht := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).1
  have hz : carry p 0 = 0 := rfl
  simp only [hz, Nat.add_zero] at ht
  omega

private theorem ng_0_1_eighteen_impossible
    (x a b : Nat) (h : NgCell x 0 1 18 a b) : False := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  omega

private theorem ng_0_0_thirteen
    (x a b : Nat) (h : NgCell x 0 0 13 a b) :
    x = 6 ∧ a = 0 ∧ b = 1 := by
  rcases h with ⟨_hx, _ha, _hb, _hl, _hh, _he⟩
  exact ⟨by omega, by omega, by omega⟩

theorem admissible_output_cannot_start_thirteen_eighteen
    (p : Nat → Nat) (L : Nat) (ha : Admissible L p) (hL : 2 ≤ L)
    (h0 : nextColumns p L 0 = 13) (h1 : nextColumns p L 1 = 18) : False := by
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
  exact ng_0_1_eighteen_impossible _ _ _
    (ng_cell p L 1 0 1 18 ha (by omega) hng hl1 hh1 h1)

theorem actual196_thirteen_eighteen_prefix_impossible
    (k W : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hcanon : Canonical (orbit 196 k) d W) (hW : 3 ≤ W)
    (h0 : columnSum d W 0 = 13) (h1 : columnSum d W 1 = 18) : False := by
  obtain ⟨a,L,_hprev,ha,hL,_hwidth,hcols⟩ :=
    actual_predecessor_three k W d hk hcanon hW
  exact admissible_output_cannot_start_thirteen_eighteen
    (columnSum a L) L ha hL
    ((hcols 0 (by omega)).trans h0)
    ((hcols 1 (by omega)).trans h1)

#print axioms P196.Actual196NongrowthAdjacency.ThirteenEighteenIncomingObstruction.admissible_output_cannot_start_thirteen_eighteen
#print axioms P196.Actual196NongrowthAdjacency.ThirteenEighteenIncomingObstruction.actual196_thirteen_eighteen_prefix_impossible
end P196.Actual196NongrowthAdjacency.ThirteenEighteenIncomingObstruction
