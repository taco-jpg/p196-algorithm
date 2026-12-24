import P196.X07AdaptiveZeros.Application
import P196.X07AdaptiveZeros.Potential

/-! Exact initial coefficients for the already established X07 phase16.
The literal phase table and its canonical interpretation are reused. -/
namespace X07AdaptiveZeros
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_admissible (r : Nat) :
    FoldedDecimal.Admissible (phaseWord 16 r).length (regularColumns r) := by
  let D := phaseWord 16 r
  have hc : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 r (by omega))
  apply NormalizationBridge.admissible_congr D.length
    (DecimalDigits.columnSum (digitAt D) D.length) (regularColumns r)
    (NormalizationBridge.canonical_admissible (val 10 D) (digitAt D) D.length hc)
  intro i hi
  simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
    columnSum_list D i hi

theorem regular_front_values (r : Nat) (hr : 20≤r) :
    regularColumns r 0=8 ∧ regularColumns r 7=3 ∧ regularColumns r r=5 := by
  have hlen := phase16_length r (by omega)
  have hf (i : Nat) (hi : i<(phaseWord 16 r).length) :
      regularColumns r i=digitAt (phaseWord 16 r) i+
        digitAt (phaseWord 16 r) (2*r+9-i) := by
    unfold regularColumns
    rw [←columnSum_list _ i hi]
    simp only [Agent422BaseDigits.columnSum,Agent422BaseDigits.reflected,hlen]
    congr 2 <;> omega
  rw [hf 0 (by omega),hf 7 (by omega),hf r (by omega)]
  simp only [phaseWord,sourceRow,Row.word,band,digitAt_append,digitAt_cons,
    digitAt_nil,digitAt_replicate_all,List.length_cons,List.length_nil,
    List.length_replicate]
  constructor
  · repeat' (first | omega | split)
  constructor
  · repeat' (first | omega | split)
  · repeat' (first | omega | split)

theorem regular_initial_potential (r : Nat) (hr : 20≤r) :
    CarryHistory.outerPotential (regularColumns r 0)+
      frontPotential (regularColumns r 7)+frontPotential (regularColumns r r)=4 := by
  obtain ⟨h0,h7,hrv⟩ := regular_front_values r hr
  rw [h0,h7,hrv]
  decide

#print axioms regular_admissible
#print axioms regular_front_values
#print axioms regular_initial_potential
end X07AdaptiveZeros
