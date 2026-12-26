import P196.Periodic.Centres.CentreEndpointDensity.Budget

/-! Complete computed column and carry semantics for literal endpoint cycles. -/
namespace CentreEndpointDensity
open PaperCentreEndpoints DecimalDigits DecimalQuantitativeMass Lychrel196
open FoldedDecimal OverflowCarryNormalization

def endpointColumn (K : Nat) (s : State) (i : Nat) : Nat :=
  if i < K then ExactLengthResidues.paddedDigits s.low i +
    ExactLengthResidues.paddedDigits s.high (K - 1 - i) else 2 * s.digit

theorem word_endpoint_column (K : Nat) (s : State) (k i : Nat)
    (hi : i < K + k) :
    columnSum (word K s k) (width K k) i = endpointColumn K s i := by
  by_cases h : i < K
  · unfold columnSum reflected endpointColumn
    rw [if_pos h, word_low K s k i h,
      word_high K s k (width K k - 1 - i) (by unfold width; omega)]
    have he : width K k - 1 - i - (K + k) = K - 1 - i := by
      unfold width
      omega
    rw [he]
  · rw [word_middle_column K s k i (by omega) hi]
    simp [endpointColumn, h]

def initialColumns (K : Nat) (s : State) (k : Nat) : Nat → Nat :=
  columnSum (word K s k) (width K k)

/-- The symbolic cycle and the original computed whole-word iteration agree
at every column, including both ends and the actual center. -/
theorem iterated_columns (K p : Nat) (s : Nat → State) (k t : Nat)
    (hK : 1 ≤ K) (hc : Cycle K p s) :
    (iterPairs (initialColumns K (s 0) k) (width K k) t).1 =
      width K (k + growth K p s t) ∧
    ∀ i, i < width K (k + growth K p s t) →
      (iterPairs (initialColumns K (s 0) k) (width K k) t).2 i =
        columnSum (word K (phase p s t) (k + growth K p s t))
          (width K (k + growth K p s t)) i := by
  have hsrc := word_canonical K (s 0) k hK (hc.2 0 hc.1).1
  obtain ⟨e, he, hq⟩ := iterPairs_representation
    (number K (s 0) k) (word K (s 0) k)
    (initialColumns K (s 0) k) (width K k) t hsrc (fun _ _ => rfl)
  have htarget := actual_cycle_canonical K p s k t hK hc
  obtain ⟨hwidth, hdigits⟩ := PaperSaturatedReturn.canonical_unique
    _ _ _ _ _ he htarget
  refine ⟨hwidth, ?_⟩
  intro i hi
  have hip : i < (iterPairs (initialColumns K (s 0) k) (width K k) t).1 := by
    omega
  rw [← hq i hip]
  unfold columnSum reflected
  rw [hdigits i hip, hwidth]
  rw [hdigits (width K (k + growth K p s t) - 1 - i) (by omega)]

theorem iterated_clock (K p : Nat) (s : Nat → State) (k t : Nat)
    (hK : 1 ≤ K) (hc : Cycle K p s) :
    carry (iterPairs (initialColumns K (s 0) k) (width K k) t).2
      (iterPairs (initialColumns K (s 0) k) (width K k) t).1 =
      gain K (phase p s t) := by
  have hh := iterated_columns K p s k t hK hc
  rw [hh.1]
  rw [carry_congr_upto _ _ _ hh.2 _ (Nat.le_refl _)]
  exact actual_cycle_clock K p s k t hK hc

end CentreEndpointDensity
