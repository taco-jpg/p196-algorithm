import P196.Actual196NongrowthAdjacency.PriorClockTen

/-!
The (10,8) branch of growth then nongrowth is impossible for a full finite
admissible row. The induction follows the two original physical carry scans
through the whole source; no future palindrome or third coefficient is used.
Source-only: strict compilation, same-object replay and imported audits pending.
-/
namespace P196.Actual196NongrowthAdjacency.PriorClockTenNoEight

open Lychrel196 DecimalDigits FoldedDecimal
open DecimalPrefixObstruction PriorClockTen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Full-width obstruction for the exact10 clock. All carry states are the
original carries of the same source and its computed successor. -/
theorem growth_nongrowth_ten_eight_impossible (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hz : carry (nextColumns q L) (L+1) = 0)
    (hQ0 : afterGrowthThenZero q L 0 = 10)
    (hQ1 : afterGrowthThenZero q L 1 = 8) : False := by
  let r := nextColumns q L
  have hhead := growth_nongrowth_head q L ha hg hz hQ0 (Or.inl hQ1)
  have hL : 3 ≤ L := hhead.1
  have hq0 : q 0 = 14 := hhead.2.1
  have hr1eq : r 1 = 4 ∧ q 1 = 9 := by
    rcases hhead.2.2.2.2 with h8 | h17
    · exact h8.2
    · have hbad := h17.1
      omega
  have hq1 : q 1 = 9 := hr1eq.2
  have hr : Admissible (L+1) r := by
    have h := NormalizationBridge.admissible_next q L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hr0 := even_no_overflow_inverse r (L+1) 0 5 hr hr.1 hz rfl
    (by simpa only [Nat.sub_zero] using hz) hQ0
  have hrhigh : carry r ((L+1)-1) = 0 := by
    simpa only [Nat.sub_zero] using hr0.2.2
  have hr1 := even_no_overflow_inverse r (L+1) 1 4 hr (by omega)
    hz hr0.2.1 hrhigh hQ1
  have htc1 : carry q 1 = 1 := by
    simp only [carry, hq0, Nat.add_zero]
  have htc2 : carry q 2 = 1 := by
    have h := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).1
    simpa only [hq1, htc1] using h
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hq0] at hd0
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  change r 1 = (q 1 + carry q 1) % 10 + extended q L (L-1) at he1
  have hth1b := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hth1 : carry q (L-1) = 0 := by
    rw [htc1, hd0, hq1, hr1eq.1] at he1
    omega
  have hth2 : carry q (L-1-1) = 0 := by
    have ht := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
    rw [hth1, hq1] at ht
    omega
  have hbase :
      q 1 = 9 ∧ carry q (1+1) = 1 ∧ carry q (L-(1+1)) = 0 ∧
      carry r (1+1) = 0 ∧ carry r ((L+1)-(1+1)) = 0 := by
    refine ⟨hq1, htc2, ?_, hr1.2.1, ?_⟩
    · simpa only [Nat.sub_sub] using hth2
    · simpa only [Nat.sub_sub] using hr1.2.2
  have hrun : ∀ i, 1 ≤ i → i < L →
      q i = 9 ∧ carry q (i+1) = 1 ∧ carry q (L-(i+1)) = 0 ∧
      carry r (i+1) = 0 ∧ carry r ((L+1)-(i+1)) = 0 := by
    intro i
    induction i with
    | zero => intro hi; omega
    | succ i ih =>
      intro hi hiL
      by_cases hi0 : i = 0
      · subst i
        exact hbase
      · have hipos : 1 ≤ i := by omega
        have hprev := ih hipos (by omega)
        have hindexT : L-1-i = L-(i+1) := by omega
        have hd := folded_delay_update q L i (by omega) ha.2.2.2.1
        rw [hindexT, hprev.1, hprev.2.2.1] at hd
        have he := folded_emission_overflow q L (i+1) hiL hg
        rw [hprev.2.1, hd] at he
        change r (i+1) = (q (i+1)+1)%10+9 at he
        have hrt := (folded_carry_transition r (L+1) (i+1)
          (by omega) hr.2.2.2.1).2
        rw [hprev.2.2.2.2] at hrt
        have hri : r (i+1) = 9 := by omega
        have hqib := ha.2.2.1 (i+1) hiL
        have hqi : q (i+1) = 9 := by omega
        have hqt := (folded_carry_transition q L (i+1) hiL ha.2.2.2.1).2
        rw [hprev.2.2.1, hqi] at hqt
        have htindex : L-1-(i+1) = L-((i+1)+1) := by omega
        have hrindex : (L+1)-1-(i+1) = (L+1)-((i+1)+1) := by omega
        have htlo := (folded_carry_transition q L (i+1) hiL ha.2.2.2.1).1
        have hrlo := (folded_carry_transition r (L+1) (i+1)
          (by omega) hr.2.2.2.1).1
        refine ⟨hqi, ?_, ?_, ?_, ?_⟩
        · simpa only [hqi, hprev.2.1] using htlo
        · rw [htindex] at hqt
          omega
        · simpa only [hri, hprev.2.2.2.1] using hrlo
        · rw [hrindex] at hrt
          omega
  have hlast := (hrun (L-1) (by omega) (by omega)).1
  have hsym := ha.2.2.2.1 0 ha.1
  simp only [Nat.sub_zero] at hsym
  omega

/-- The obstruction transports across the supplied actual canonical rows,
retaining their independent widths until canonical uniqueness identifies them. -/
theorem canonical_growth_nongrowth_second_ne_eight
    (n : Nat) (d e f : Nat → Nat) (L W V : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e W)
    (hf : Canonical (step (step n)) f V)
    (hg : carry (columnSum d L) L = 1)
    (hz : carry (columnSum e W) W = 0)
    (hQ0 : columnSum f V 0 = 10) : columnSum f V 1 ≠ 8 := by
  intro hQ1
  have hfirst := canonical_next_overflow n d L hd hg
  obtain ⟨hw, hcols⟩ := canonical_columns_agree (step n)
    (extended (columnSum d L) L) e (L+1) W hfirst he
  subst W
  let r := nextColumns (columnSum d L) L
  have hcolsR : ∀ i, i < L+1 → r i = columnSum e (L+1) i := by
    intro i hi
    simpa only [r, nextColumns, hg, Nat.one_ne_zero, if_false] using hcols i hi
  have hzR : carry r (L+1) = 0 :=
    (carry_congr_upto r (columnSum e (L+1)) (L+1) hcolsR
      (L+1) (Nat.le_refl _)).trans hz
  obtain ⟨f', hf', hrep⟩ := representation_next (step n) e r (L+1) he
    (fun i hi => (hcolsR i hi).symm)
  have hrw : nextWidth r (L+1) = L+1 := by
    simp only [nextWidth, hzR, if_true]
  rw [hrw] at hf' hrep
  obtain ⟨hv, hcolsQ⟩ := canonical_columns_agree (step (step n)) f' f
    (L+1) V hf' hf
  subst V
  have hphysical : ∀ i, i < L+1 →
      afterGrowthThenZero (columnSum d L) L i = columnSum f (L+1) i := by
    intro i hi
    exact (hrep i hi).symm.trans (hcolsQ i hi)
  have hLpos := hd.1
  exact growth_nongrowth_ten_eight_impossible (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hd) hg hzR
    ((hphysical 0 (by omega)).trans hQ0)
    ((hphysical 1 (by omega)).trans hQ1)

/-- Literal original196 times for this necessary two-step exclusion.
There is no future-palindrome, first-hit, or third-coefficient hypothesis. -/
theorem actual196_growth_nongrowth_second_ne_eight
    (t : Nat) (d e f : Nat → Nat) (L W V : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t+1)) e W)
    (hf : Canonical (orbit 196 (t+2)) f V)
    (hg : carry (columnSum d L) L = 1)
    (hz : carry (columnSum e W) W = 0)
    (hQ0 : columnSum f V 0 = 10) : columnSum f V 1 ≠ 8 := by
  exact canonical_growth_nongrowth_second_ne_eight (orbit 196 t) d e f L W V hd
    (by simpa only [orbit] using he) (by simpa only [orbit] using hf) hg hz hQ0

#print axioms growth_nongrowth_ten_eight_impossible
#print axioms canonical_growth_nongrowth_second_ne_eight
#print axioms actual196_growth_nongrowth_second_ne_eight

end P196.Actual196NongrowthAdjacency.PriorClockTenNoEight
