import P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingComposition

/-!
SOURCE_ONLY_NATIVE_PENDING.
The one-step prefix5/2/10/4/0 and two-step prefix10/5/0/9/0
exclusions apply to the supplied canonical digits of the SAME numerical value.
The actual196 statements require only the stated time and width guards.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingNumeric

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingComposition

set_option autoImplicit false
set_option Elab.async false

private theorem canonical_step_pair_transport
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) :
    ∃ a V, Canonical n a V ∧
      nextWidth (columnSum a V) V = L ∧
      ∀ i, i < L →
        columnSum d L i = nextColumns (columnSum a V) V i := by
  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn
  obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next
    n a (columnSum a V) V ha (fun _ _ => rfl)
  have hW : nextWidth (columnSum a V) V = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step n) e (nextWidth (columnSum a V) V) he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)
  rw [hW] at he hrep
  have hsame : ∀ i, i < L → columnSum d L i = columnSum e L i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (step n) (step n) d e L hd he).mp rfl
  refine ⟨a, V, ha, hW, ?_⟩
  intro i hi
  exact (hsame i hi).trans (hrep i hi)

theorem reverse_add_five_two_ten_four_zero_impossible
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 5 ≤ L)
    (h0 : columnSum d L 0 = 5) (h1 : columnSum d L 1 = 2)
    (h2 : columnSum d L 2 = 10) (h3 : columnSum d L 3 = 4)
    (h4 : columnSum d L 4 = 0) : False := by
  obtain ⟨a, V, ha, hW, hjoin⟩ := canonical_step_pair_transport n d L hn hd
  have hv : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible n a V ha
  exact all_clock_five_two_ten_four_zero_impossible (columnSum a V) V hv
    (by simpa only [hW] using hL)
    ((hjoin 0 (by omega)).symm.trans h0)
    ((hjoin 1 (by omega)).symm.trans h1)
    ((hjoin 2 (by omega)).symm.trans h2)
    ((hjoin 3 (by omega)).symm.trans h3)
    ((hjoin 4 (by omega)).symm.trans h4)

theorem two_steps_ten_five_zero_nine_zero_impossible
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step (step n)) d L) (hL : 5 ≤ L)
    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 0) (h3 : columnSum d L 3 = 9)
    (h4 : columnSum d L 4 = 0) : False := by
  have hn' : 0 < step n := by
    simpa only [Lychrel196.orbit] using
      (DecimalDigits.orbit_positive n hn 1)
  obtain ⟨a, V, ha, hW, hjoin⟩ :=
    canonical_step_pair_transport (step n) d L hn' hd
  have hv : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (step n) a V ha
  obtain ⟨_, hV, ha0, ha1, ha2, ha3, ha4⟩ :=
    ten_five_zero_nine_zero_forces_five_two_ten_four_zero (columnSum a V) V hv
      (by simpa only [hW] using hL)
      ((hjoin 0 (by omega)).symm.trans h0)
      ((hjoin 1 (by omega)).symm.trans h1)
      ((hjoin 2 (by omega)).symm.trans h2)
      ((hjoin 3 (by omega)).symm.trans h3)
      ((hjoin 4 (by omega)).symm.trans h4)
  exact reverse_add_five_two_ten_four_zero_impossible
    n a V hn ha hV ha0 ha1 ha2 ha3 ha4

theorem actual196_five_two_ten_four_zero_impossible
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 1 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 5 ≤ L)
    (h0 : columnSum d L 0 = 5) (h1 : columnSum d L 1 = 2)
    (h2 : columnSum d L 2 = 10) (h3 : columnSum d L 3 = 4)
    (h4 : columnSum d L 4 = 0) : False := by
  cases k with
  | zero => omega
  | succ k =>
      have hn : 0 < orbit 196 k :=
        DecimalDigits.orbit_positive 196 (by decide) k
      have hd' : Canonical (step (orbit 196 k)) d L := by
        simpa only [Lychrel196.orbit] using hd
      exact reverse_add_five_two_ten_four_zero_impossible
        (orbit 196 k) d L hn hd' hL h0 h1 h2 h3 h4

theorem actual196_ten_five_zero_nine_zero_impossible
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 2 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 5 ≤ L)
    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 0) (h3 : columnSum d L 3 = 9)
    (h4 : columnSum d L 4 = 0) : False := by
  cases k with
  | zero => omega
  | succ k =>
      cases k with
      | zero => omega
      | succ k =>
          have hn : 0 < orbit 196 k :=
            DecimalDigits.orbit_positive 196 (by decide) k
          have hd' : Canonical (step (step (orbit 196 k))) d L := by
            simpa only [Lychrel196.orbit] using hd
          exact two_steps_ten_five_zero_nine_zero_impossible
            (orbit 196 k) d L hn hd' hL h0 h1 h2 h3 h4

#print axioms reverse_add_five_two_ten_four_zero_impossible
#print axioms two_steps_ten_five_zero_nine_zero_impossible
#print axioms actual196_five_two_ten_four_zero_impossible
#print axioms actual196_ten_five_zero_nine_zero_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingNumeric
