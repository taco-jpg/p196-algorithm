import P196.Agent124ForwardInvariant.A124W3Tree

/-!
Exact lookup diagnostics in the existing accepted A124W3 table.
These four stored triples provide no exclusion for the source-nine E8 route.
This is attributed table reuse with zero independent mathematical credit.
-/
namespace Actual196A124HeadEighteenLookup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem four_triples_retained :
    Agent124.CodeCert.R Agent124.FwdW3.fset [18, 2, 3] = some 0 ∧
    Agent124.CodeCert.R Agent124.FwdW3.fset [18, 2, 12] = some 0 ∧
    Agent124.CodeCert.R Agent124.FwdW3.fset [18, 11, 3] = some 0 ∧
    Agent124.CodeCert.R Agent124.FwdW3.fset [18, 11, 12] = some 0 := by
  decide +kernel

#print axioms four_triples_retained

end Actual196A124HeadEighteenLookup
