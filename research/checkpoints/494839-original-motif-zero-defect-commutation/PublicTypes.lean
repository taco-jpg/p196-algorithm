import P196.OriginalMotifZeroDefectCommutation

/-! Complete imported public types; ordinary Lean elaboration only.
SOURCE_ONLY_UNCOMPILED. Every complete public theorem type is retained. -/
open DecimalDigits
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue

set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (xs : List Nat)
    (hBound : ∀ q ∈ xs, q ≤ 18),
    coefficientValue xs = coefficientValue xs.reverse ↔ xs = xs.reverse :=
  @P196.OriginalMotifZeroDefectCommutation.bounded_reverse_value_eq_iff

example :
    ∀ (f : Frame)
    (hBound : ∀ q ∈ f.motif ++
      fullCoefficients (⟨f.right, f.center⟩ : Word), q ≤ 18),
    centralDefect f = 0 ↔
      f.motif ++ fullCoefficients (⟨f.right, f.center⟩ : Word) =
      fullCoefficients (⟨f.right, f.center⟩ : Word) ++ f.motif.reverse :=
  @P196.OriginalMotifZeroDefectCommutation.centralDefect_zero_iff_commutation

example :
    ∀ {a b : Frame}
    (e : MotifEdge a b),
    centralDefect a = 0 ↔
      a.motif ++ fullCoefficients (⟨a.right, a.center⟩ : Word) =
      fullCoefficients (⟨a.right, a.center⟩ : Word) ++ a.motif.reverse :=
  @P196.OriginalMotifZeroDefectCommutation.motif_edge_zero_defect_iff_commutation

#print axioms P196.OriginalMotifZeroDefectCommutation.bounded_reverse_value_eq_iff
#print axioms P196.OriginalMotifZeroDefectCommutation.centralDefect_zero_iff_commutation
#print axioms P196.OriginalMotifZeroDefectCommutation.motif_edge_zero_defect_iff_commutation
