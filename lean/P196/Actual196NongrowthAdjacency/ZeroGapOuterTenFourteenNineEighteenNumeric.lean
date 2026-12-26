import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes

/-!
SOURCE_ONLY_NATIVE_PENDING.
A numerical attachment of the all-clock folded10/14/9/18 obstruction.
The supplied target digits represent the exact step n; the proof identifies
their width and every paired column with the transported canonical step.
The actual196 corollary retains the supplied canonical representation and
only requires the explicit positive-time and width premises below.
No original-orbit avoidance or whole P196 conclusion is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes

set_option autoImplicit false
set_option Elab.async false

theorem reverse_add_ten_fourteen_nine_eighteen_impossible
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 14)
    (h2 : columnSum d L 2 = 9) (h3 : columnSum d L 3 = 18) : False := by
  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn
  let v : Nat → Nat := columnSum a V
  have hv : Admissible V v :=
    NormalizationBridge.canonical_admissible n a V ha
  obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next
    n a v V ha (fun _ _ => rfl)
  have hW : nextWidth v V = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step n) e (nextWidth v V) he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)
  rw [hW] at he hrep
  have hsame : ∀ i, i < L → columnSum d L i = columnSum e L i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (step n) (step n) d e L hd he).mp rfl
  have hjoin : ∀ i, i < L → columnSum d L i = nextColumns v V i := by
    intro i hi
    exact (hsame i hi).trans (hrep i hi)
  exact all_clock_ten_fourteen_nine_eighteen_impossible v V hv (by omega)
    ((hjoin 0 (by omega)).symm.trans h0)
    ((hjoin 1 (by omega)).symm.trans h1)
    ((hjoin 2 (by omega)).symm.trans h2)
    ((hjoin 3 (by omega)).symm.trans h3)

theorem actual196_ten_fourteen_nine_eighteen_impossible
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 1 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 14)
    (h2 : columnSum d L 2 = 9) (h3 : columnSum d L 3 = 18) : False := by
  cases k with
  | zero => omega
  | succ k =>
      have hn : 0 < orbit 196 k :=
        DecimalDigits.orbit_positive 196 (by decide) k
      have hd' : Canonical (step (orbit 196 k)) d L := by
        simpa only [Lychrel196.orbit] using hd
      exact reverse_add_ten_fourteen_nine_eighteen_impossible
        (orbit 196 k) d L hn hd' hL h0 h1 h2 h3

#print axioms reverse_add_ten_fourteen_nine_eighteen_impossible
#print axioms actual196_ten_fourteen_nine_eighteen_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric
