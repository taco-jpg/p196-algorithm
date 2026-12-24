import P196.Direct196Nongrowth.IncomingNineEighteen
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
General two-head inverse for an overflowing predecessor of an actual
paired word beginning10 and8-or17. The third coefficient is unrestricted.
The original IncomingNineEighteen theorem is reused for the next earlier
source, so no established nine-eighteen inverse is reproved.
Source-only: strict compilation, official same-object replay, and imported
intended-type/axiom audits remain required.
-/
namespace P196.Actual196NongrowthAdjacency.OneNineGrowthHead

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- One actual overflowing predecessor of outer10/second8-or17 has
outer9/second18. In particular the output second coefficient is8. -/
theorem overflow_head_ten_eight (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L) (hg : carry r L = 1)
    (h0 : nextColumns r L 0 = 10)
    (h1 : nextColumns r L 1 = 8 ∨ nextColumns r L 1 = 17) :
    3 ≤ L ∧ r 0 = 9 ∧ r 1 = 18 ∧ nextColumns r L 1 = 8 := by
  have hb0 := ha.2.2.1 0 (by omega)
  have hb1 := ha.2.2.1 1 (by omega)
  have hc1b := carry_bounded r L ha.2.2.1 1 (by omega)
  have hout := next_column_overflow_outer r L ha.1 hg
  have hr0 : r 0 = 9 := by omega
  have hc1 : carry r 1 = 0 := by
    change (r 0 + 0) / 10 = 0
    rw [hr0]
  have hhigh1b := carry_bounded r L ha.2.2.1 (L-1) (by omega)
  have hhigh2b := carry_bounded r L ha.2.2.1 (L-2) (by omega)
  have ht0 := (folded_carry_transition r L 0 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero, hg, hr0] at ht0
  have hhigh1 : carry r (L-1) = 1 := by omega
  have hd0 := folded_delay_update r L 0 (by omega) ha.2.2.2.1
  change extended r L (L-1) = (r 0 + carry r (L-1)) % 10 at hd0
  have hd : extended r L (L-1) = 0 := by
    simpa only [hr0, hhigh1] using hd0
  have he1 := folded_emission_overflow r L 1 (by omega) hg
  rw [hc1, hd] at he1
  simp only [Nat.add_zero] at he1
  have ht1 := (folded_carry_transition r L 1 (by omega) ha.2.2.2.1).2
  rw [show L-1-1 = L-2 by omega, hhigh1] at ht1
  have hr1 : r 1 = 18 := by
    have hf : ∀ a : Fin 19, ∀ b : Fin 2,
        1 = (a.val + b.val) / 10 →
        (a.val % 10 = 8 ∨ a.val % 10 = 17) → a.val = 18 := by
      decide
    exact hf ⟨r 1, Nat.lt_succ_of_le hb1⟩
      ⟨carry r (L-2), Nat.lt_succ_of_le hhigh2b⟩ ht1
      (by simpa only [he1] using h1)
  have ho1 : nextColumns r L 1 = 8 := by
    simpa only [hr1] using he1
  have hL3 : 3 ≤ L := by
    by_cases heq : L = 2
    · have hs := ha.2.2.2.1 0 (by omega)
      have hs01 : r 0 = r 1 := by simpa only [heq] using hs
      omega
    · omega
  exact ⟨hL3, hr0, hr1, ho1⟩

/-- Canonical transport retains the supplied original predecessor and
output, deriving their width relation from the actual growth. -/
theorem canonical_growth_head_ten_eight
    (n : Nat) (d e : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e W)
    (hW : 3 ≤ W) (hg : carry (columnSum d L) L = 1)
    (h0 : columnSum e W 0 = 10)
    (h1 : columnSum e W 1 = 8 ∨ columnSum e W 1 = 17) :
    W = L+1 ∧ 3 ≤ L ∧ columnSum d L 0 = 9 ∧
      columnSum d L 1 = 18 ∧ columnSum e W 1 = 8 := by
  let r := columnSum d L
  change carry r L = 1 at hg
  have ha := NormalizationBridge.canonical_admissible n d L hd
  have hcan := canonical_next_overflow n d L hd hg
  obtain ⟨hw, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) (extended r L) e (L+1) W hcan he
  have hjoin : ∀ i, i < L+1 → nextColumns r L i = columnSum e W i := by
    intro i hi
    simpa only [nextColumns, hg, Nat.one_ne_zero, if_false] using hcols i hi
  have hraw0 : nextColumns r L 0 = 10 := (hjoin 0 (by omega)).trans h0
  have hraw1 : nextColumns r L 1 = 8 ∨ nextColumns r L 1 = 17 := by
    rw [hjoin 1 (by omega)]
    exact h1
  obtain ⟨hL3, hr0, hr1, hout1⟩ :=
    overflow_head_ten_eight r L ha (by omega) hg hraw0 hraw1
  exact ⟨hw.symm, hL3, hr0, hr1, (hjoin 1 (by omega)).symm.trans hout1⟩

/-- At two consecutive actual predecessors, the last transition's growth
forces the previous transition to grow too. Reuse the accepted original
nine-eighteen inverse for that earlier transition; the third column is free. -/
theorem canonical_double_growth_head_ten_eight
    (n : Nat) (d e f : Nat → Nat) (L W V : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e W)
    (hf : Canonical (step (step n)) f V) (hL : 2 ≤ L) (hV : 3 ≤ V)
    (hg : carry (columnSum e W) W = 1)
    (h0 : columnSum f V 0 = 10)
    (h1 : columnSum f V 1 = 8 ∨ columnSum f V 1 = 17) :
    carry (columnSum d L) L = 1 ∧
      W = L+1 ∧ V = W+1 ∧
      columnSum d L 0 = 18 ∧ columnSum d L 1 = 18 ∧
      columnSum e W 0 = 9 ∧ columnSum e W 1 = 18 ∧
      columnSum f V 1 = 8 := by
  obtain ⟨hVW, hW, he0, he1, hf1⟩ :=
    canonical_growth_head_ten_eight (step n) e f W V he hf hV hg h0 h1
  let q := columnSum d L
  have ha := NormalizationBridge.canonical_admissible n d L hd
  obtain ⟨a, hcan, hrep⟩ := representation_next n d q L hd (fun _ _ => rfl)
  obtain ⟨hwidth, hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) a e (nextWidth q L) W hcan he
  have hq0 : nextColumns q L 0 = 9 :=
    (hrep 0 (by omega)).symm.trans ((hcols 0 (by omega)).trans he0)
  have hq1 : nextColumns q L 1 = 18 :=
    (hrep 1 (by omega)).symm.trans ((hcols 1 (by omega)).trans he1)
  obtain ⟨hc, hd0, hd1⟩ := Direct196Nongrowth.incoming_nine_eighteen q L ha hL hq0 hq1
  have hw : W = L+1 := by
    simpa only [nextWidth, hc, Nat.one_ne_zero, if_false] using hwidth.symm
  exact ⟨hc, hw, hVW, hd0, hd1, he0, he1, hf1⟩

#print axioms overflow_head_ten_eight
#print axioms canonical_growth_head_ten_eight
#print axioms canonical_double_growth_head_ten_eight

end P196.Actual196NongrowthAdjacency.OneNineGrowthHead
