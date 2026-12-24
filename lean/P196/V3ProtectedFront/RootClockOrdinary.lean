import P196.V3ProtectedFront.RootClockCriterion
import P196.PaperX07Predecessors.DecimalBridge

/-! The head-eight actual-carry criterion on the existing ordinary decimal
orbit. Initial columns are those of the canonical digits of n itself.
There is no sourceWord valuation, and hence no hidden one-step shift. -/
namespace V3ProtectedFront.RootClockOrdinary
open DecimalDigits FoldedDecimal OverflowCarryNormalization

private theorem actual_width (n : Nat) (d q : Nat → Nat) (L t : Nat)
    (hc : Canonical n d L)
    (hrep : ∀ i, i<L → columnSum d L i=q i) :
    ScalarOrbit.widthAt q L t =
      DecimalQuantitativeMass.decimalLength (Agent120.Neutral.orbit 10 n t) := by
  obtain ⟨e,he,_⟩ := iterPairs_representation n d q L t hc hrep
  have hh := DecimalQuantitativeMass.decimalLength_of_canonical
    (Lychrel196.orbit n t) e (iterPairs q L t).1 he
  simpa only [PaperX07Predecessors.decimal_orbit_eq,ScalarOrbit.widthAt] using hh.symm

/-- Carry zero at an actual head-eight state forces failure of the ordinary
decimal length clock within nine transitions, at index at most eight. -/
theorem ordinary_zero_carry_clock_mismatch
    (n : Nat) (d q : Nat → Nat) (L start : Nat)
    (hc : Canonical n d L)
    (hrep : ∀ i, i<L → columnSum d L i=q i)
    (hhead : ScalarOrbit.outerAt q L start=8)
    (hzero : ScalarOrbit.controlAt q L start=false) :
    ∃ t, t≤8 ∧
      DecimalQuantitativeMass.decimalLength
          (Agent120.Neutral.orbit 10 n (start+t+1)) ≠
        DecimalQuantitativeMass.decimalLength
          (Agent120.Neutral.orbit 10 n (start+t)) + t%2 := by
  have had : Admissible L q := NormalizationBridge.admissible_congr _ _ _
    (NormalizationBridge.canonical_admissible n d L hc) hrep
  obtain ⟨t,ht,hm⟩ := RootClockCriterion.orbit_zero_carry_clock_mismatch
    q L start had hhead hzero
  have hw := ScalarOrbit.widthAt_succ q L (start+t) had
  rw [actual_width n d q L (start+t+1) hc hrep,
    actual_width n d q L (start+t) hc hrep] at hw
  refine ⟨t,ht,?_⟩
  intro he
  apply hm
  omega

#print axioms ordinary_zero_carry_clock_mismatch
end V3ProtectedFront.RootClockOrdinary
