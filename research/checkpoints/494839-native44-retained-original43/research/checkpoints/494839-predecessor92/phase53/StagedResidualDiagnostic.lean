import Std

namespace StagedResidualDiagnostic
theorem residual_of_guards (R : List (Nat × Nat)) (x w v : Nat)
    (C5 : Bool) (C6 : Nat → Bool) (hv : v≤18)
    (hc : decide ((x,w) ∈ R) || !C5 ||
      (List.range 19).all (fun u => !(C6 u))=true)
    (h5 : C5=true) (h6 : C6 v=true) : (x,w) ∈ R := by
  by_cases hn : (x,w) ∈ R
  · exact hn
  · have ha : (List.range 19).all (fun u => !(C6 u))=true := by
      simpa [hn,h5] using hc
    have hh := List.all_eq_true.mp ha v
      (List.mem_range.mpr (Nat.lt_succ_of_le hv))
    simp [h6] at hh

#print axioms residual_of_guards
end StagedResidualDiagnostic
