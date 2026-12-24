import P196.PaperBandBudgets.Budget

/-!
# Original-coefficient emissions for an actual nongrowth step

INACTIVE SOURCE DRAFT: not compiled or kernel-replayed.

A reset cut is described entirely by original coefficients: either the
prefix consists of nines, or its last nonnine coefficient fixes the cut.
No carry or successor operation occurs in either relation's definition.

The equivalences below bind these descriptions to the same actual word,
including cut zero, the terminal cut, and width-one nongrowth inputs.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Original coefficients determine a cut from the last preceding
nonnine, with the literal zero inlet when the entire prefix is neutral. -/
def OriginalResetCut (q : Nat → Nat) (i c : Nat) : Prop :=
  (c = 0 ∧ ∀ j, j < i → q j = 9) ∨
    ∃ j, j < i ∧ q j ≠ 9 ∧ c = kap (q j) ∧
      ∀ k, j < k → k < i → q k = 9

private theorem carry_constant_across_nine_cut
    (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hab : a ≤ b) (hb : b ≤ L)
    (hnine : ∀ j, a ≤ j → j < b → q j = 9) :
    carry q b = carry q a := by
  by_cases he : a = b
  · subst b
    rfl
  · have hcarry := band_carry q L a b 9 ha (by omega) hb hnine b
      (by omega) (Nat.le_refl b)
    have hbit := carry_bounded q L ha.2.2.1 a (by omega)
    exact hcarry.trans (run_nine_arithmetic (carry q a) hbit).1

/-- The original reset-cut description is exact at every physical cut,
including the two boundary cuts. -/
theorem original_reset_cut_iff
    (q : Nat → Nat) (L i c : Nat)
    (ha : Admissible L q) (hi : i ≤ L) :
    OriginalResetCut q i c ↔ carry q i = c := by
  constructor
  · rintro (⟨hc, hnine⟩ | ⟨j, hji, hqj, hc, hnine⟩)
    · have hcarry := carry_constant_across_nine_cut q L 0 i ha
        (Nat.zero_le i) hi (fun j _ hj => hnine j hj)
      exact hcarry.trans hc.symm
    · have hreset := PaperCompanionRuns.carry_reset q L (q j) j ha
        (by omega) rfl hqj
      have hcarry := carry_constant_across_nine_cut q L (j + 1) i ha
        (by omega) hi (fun k hk hki => hnine k (by omega) hki)
      exact hcarry.trans (hreset.trans hc.symm)
  · intro hc
    by_cases hi0 : i = 0
    · subst i
      left
      refine ⟨hc.symm, ?_⟩
      intro j hj
      omega
    · have hip : 0 < i := by omega
      by_cases hprev : q (i - 1) = 9
      · obtain ⟨a, b, hr, hai, hib⟩ :=
          maximal_run_exists q L 9 (i - 1) (by omega) hprev
        have hcarry : carry q i = carry q a :=
          carry_constant_across_nine_cut q L a i ha (by omega) hi
            (fun k hk hki => hr.2.2.1 k hk (by omega))
        by_cases ha0 : a = 0
        · subst a
          left
          refine ⟨hc.symm.trans hcarry, ?_⟩
          intro j hj
          exact hr.2.2.1 j (Nat.zero_le j) (by omega)
        · right
          have hnon : q (a - 1) ≠ 9 :=
            hr.2.2.2.1.resolve_left ha0
          have hreset : carry q a = kap (q (a - 1)) := by
            have h := PaperCompanionRuns.carry_reset q L (q (a - 1))
              (a - 1) ha (by omega) rfl hnon
            simpa only [show a - 1 + 1 = a by omega] using h
          refine ⟨a - 1, by omega, hnon,
            hc.symm.trans (hcarry.trans hreset), ?_⟩
          intro k hk hki
          exact hr.2.2.1 k (by omega) (by omega)
      · right
        have hreset : carry q i = kap (q (i - 1)) := by
          have h := PaperCompanionRuns.carry_reset q L (q (i - 1))
            (i - 1) ha (by omega) rfl hprev
          simpa only [show i - 1 + 1 = i by omega] using h
        refine ⟨i - 1, by omega, hprev, hc.symm.trans hreset, ?_⟩
        intro k hk hki
        omega

/-- The nongrowth successor coefficient is expressed only through the
original word and its two original reset-cut descriptions. -/
def OriginalNongrowthEmission (q : Nat → Nat) (L i v : Nat) : Prop :=
  i < L ∧ ∃ a b, OriginalResetCut q i a ∧
    OriginalResetCut q (L - 1 - i) b ∧
      v = (q i + a) % 10 + (q i + b) % 10

/-- Every original emission describes exactly the actual successor
coefficient, with both inlet values bound to the same original word. -/
theorem original_nongrowth_emission_iff
    (q : Nat → Nat) (L i v : Nat)
    (ha : Admissible L q) (hg : carry q L = 0) (hi : i < L) :
    OriginalNongrowthEmission q L i v ↔ nextColumns q L i = v := by
  have hnext := next_no_overflow q L i ha hg hi
  constructor
  · rintro ⟨_, a, b, hleft, hright, hv⟩
    have hca : carry q i = a :=
      (original_reset_cut_iff q L i a ha (by omega)).mp hleft
    have hcb : carry q (L - 1 - i) = b :=
      (original_reset_cut_iff q L (L - 1 - i) b ha (by omega)).mp hright
    rw [hnext, hca, hcb]
    exact hv.symm
  · intro hv
    refine ⟨hi, carry q i, carry q (L - 1 - i), ?_, ?_, ?_⟩
    · exact (original_reset_cut_iff q L i (carry q i) ha (by omega)).mpr rfl
    · exact (original_reset_cut_iff q L (L - 1 - i)
        (carry q (L - 1 - i)) ha (by omega)).mpr rfl
    · exact hv.symm.trans hnext

#print axioms original_reset_cut_iff
#print axioms original_nongrowth_emission_iff

end Direct196Nongrowth
