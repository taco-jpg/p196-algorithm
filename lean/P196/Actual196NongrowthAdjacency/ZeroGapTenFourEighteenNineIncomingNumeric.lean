import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile

/-!
SOURCE_ONLY_NATIVE_PENDING.

A numerical attachment of the raw incoming10/4/18/9 profile.
The supplied target digits represent the exact one-step orbit of n.
The proof constructs a canonical predecessor of that SAME n and identifies
every finite paired column of the supplied target with its exact successor.
Both source and target width are at least9; the nongrowing source is5/2/9/4
with the displayed low and reflected cuts.
The actual196 corollary derives the immediate predecessor internally from
the explicit age-at-least-one premise. No occurrence claim is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile

set_option autoImplicit false
set_option Elab.async false

theorem one_reverse_add_ten_four_eighteen_nine_incoming_profile
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (orbit n 1) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18) (h3 : columnSum d L 3 = 9) :
    ∃ (a : Nat → Nat) (V : Nat) (v : Nat → Nat),
      Canonical n a V ∧ v = columnSum a V ∧
      Admissible V v ∧ V = L ∧ nextWidth v V = L ∧
      (∀ i, i < L → columnSum d L i = nextColumns v V i) ∧
      4 ≤ V ∧ 9 ≤ V ∧ 9 ≤ L ∧ carry v V = 0 ∧
      v 0 = 5 ∧ v 1 = 2 ∧ v 2 = 9 ∧ v 3 = 4 ∧
      carry v 1 = 0 ∧ carry v 2 = 0 ∧
      carry v 3 = 0 ∧ carry v 4 = 0 ∧
      carry v (V - 1) = 0 ∧ carry v (V - 2) = 0 ∧
      carry v (V - 3) = 0 ∧ carry v (V - 4) = 1 := by
  have hdStep : Canonical (step n) d L := by
    simpa only [Lychrel196.orbit] using hd
  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn
  let v : Nat → Nat := columnSum a V
  have hv : Admissible V v :=
    NormalizationBridge.canonical_admissible n a V ha
  obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next
    n a v V ha (fun _ _ => rfl)
  have hW : nextWidth v V = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step n) e (nextWidth v V) he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hdStep)
  rw [hW] at he hrep
  have hsame : ∀ i, i < L → columnSum d L i = columnSum e L i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (step n) (step n) d e L hdStep he).mp rfl
  have hjoin : ∀ i, i < L → columnSum d L i = nextColumns v V i := by
    intro i hi
    exact (hsame i hi).trans (hrep i hi)
  obtain ⟨hV, hV9, hNG, hv0, hv1, hv2, hv3,
      hl1, hl2, hl3, hl4, hh1, hh2, hh3, hh4⟩ :=
    ten_four_eighteen_nine_incoming_profile v V hv (by omega)
      ((hjoin 0 (by omega)).symm.trans h0)
      ((hjoin 1 (by omega)).symm.trans h1)
      ((hjoin 2 (by omega)).symm.trans h2)
      ((hjoin 3 (by omega)).symm.trans h3)
  have hVL : V = L := by
    simpa [nextWidth, hNG] using hW
  exact ⟨a, V, v, ha, rfl, hv, hVL, hW, hjoin,
    hV, hV9, by omega, hNG, hv0, hv1, hv2, hv3,
    hl1, hl2, hl3, hl4, hh1, hh2, hh3, hh4⟩

theorem actual196_ten_four_eighteen_nine_incoming_profile
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 1 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18) (h3 : columnSum d L 3 = 9) :
    ∃ (a : Nat → Nat) (V : Nat) (v : Nat → Nat),
      Canonical (orbit 196 (k - 1)) a V ∧ v = columnSum a V ∧
      Admissible V v ∧ V = L ∧ nextWidth v V = L ∧
      (∀ i, i < L → columnSum d L i = nextColumns v V i) ∧
      4 ≤ V ∧ 9 ≤ V ∧ 9 ≤ L ∧ carry v V = 0 ∧
      v 0 = 5 ∧ v 1 = 2 ∧ v 2 = 9 ∧ v 3 = 4 ∧
      carry v 1 = 0 ∧ carry v 2 = 0 ∧
      carry v 3 = 0 ∧ carry v 4 = 0 ∧
      carry v (V - 1) = 0 ∧ carry v (V - 2) = 0 ∧
      carry v (V - 3) = 0 ∧ carry v (V - 4) = 1 := by
  have hage : k - 1 + 1 = k := by omega
  have htime : orbit (orbit 196 (k - 1)) 1 = orbit 196 k := by
    have h := (LychrelCertificates.orbit_add 196 (k - 1) 1).symm
    simpa only [hage] using h
  have hcan : Canonical (orbit (orbit 196 (k - 1)) 1) d L := by
    rw [htime]
    exact hd
  exact one_reverse_add_ten_four_eighteen_nine_incoming_profile
    (orbit 196 (k - 1)) d L
    (DecimalDigits.orbit_positive 196 (by decide) (k - 1))
    hcan hL h0 h1 h2 h3

#print axioms one_reverse_add_ten_four_eighteen_nine_incoming_profile
#print axioms actual196_ten_four_eighteen_nine_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric
