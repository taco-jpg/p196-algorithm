import P196.Agent124ForwardInvariant.A124W3Tree

/-! Exact diagnostic membership only. These four retained prefixes give no
actual orbit reachability or exclusion. The accepted set is reused. -/
namespace CandidateForwardSetDiagnostics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem five_one_eighteen_retained :
    Agent124.CodeCert.R Agent124.FwdW3.fset [5,1,18] = some 0 := by decide

theorem five_six_eight_retained :
    Agent124.CodeCert.R Agent124.FwdW3.fset [5,6,8] = some 0 := by decide

theorem nine_nine_zero_retained :
    Agent124.CodeCert.R Agent124.FwdW3.fset [9,9,0] = some 0 := by decide

theorem nine_nine_five_retained :
    Agent124.CodeCert.R Agent124.FwdW3.fset [9,9,5] = some 0 := by decide

#print axioms five_one_eighteen_retained
#print axioms five_six_eight_retained
#print axioms nine_nine_zero_retained
#print axioms nine_nine_five_retained
end CandidateForwardSetDiagnostics

