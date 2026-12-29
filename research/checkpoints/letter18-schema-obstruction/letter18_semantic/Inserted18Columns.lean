import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace Fusion196.Inserted18
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate

set_option autoImplicit false
set_option Elab.async false

/-- Insert a literal block into the paired half; retain the complete suffix
and the exact original center. -/
def inserted (pre suf : List Nat) (center : Option Nat) (m : Nat) : Word :=
  ⟨pre ++ List.replicate m 18 ++ suf, center⟩

theorem inserted_width_bound (pre suf : List Nat) (center : Option Nat)
    (m : Nat) :
    pre.length + m ≤ width (inserted pre suf center m) := by
  simp only [width, fullCoefficients, inserted, List.length_append,
    List.length_replicate, List.length_reverse]
  omega

theorem inserted_columns_eighteen (pre suf : List Nat)
    (center : Option Nat) (m i : Nat)
    (hlo : pre.length ≤ i) (hhi : i < pre.length + m) :
    columns (inserted pre suf center m) i = 18 := by
  have h0 : ¬ i < pre.length := by omega
  have h1 : i - pre.length < m := by omega
  simp only [columns, fullCoefficients, inserted, List.append_assoc,
    List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate,
    List.getElem?_replicate, h0, h1, if_false, if_true, Option.getD_some]

end Fusion196.Inserted18
