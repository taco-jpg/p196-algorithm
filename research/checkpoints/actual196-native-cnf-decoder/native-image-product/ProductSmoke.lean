import ProductCounter
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
open Agent107.FoldedDFA Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def rejectAll : DFA 1 where
  positive := by decide
  step _ _ := 0
  final _ _ := false
def acceptAll : DFA 1 where
  positive := by decide
  step _ _ := 0
  final _ _ := true
theorem seed_clash_path : checkCounter rejectAll rejectAll ⟨[7],some 18⟩ [.seven] = true := by decide +kernel
theorem one_digit_clash_path : checkCounter acceptAll safeMonitor ⟨[],some 4⟩ [] = true := by decide +kernel
theorem incomplete_seed_cert : checkCert rejectAll safeMonitor [origin rejectAll safeMonitor,(.seven,1)] = false := by decide +kernel
theorem universal_target_cert : checkCert rejectAll acceptAll (cells 1 1) = true := by
  simp only [checkCert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',all_cells,true_and]
  intro a _
  simp [clash,acceptAll]
#print axioms seed_clash_path
#print axioms one_digit_clash_path
#print axioms incomplete_seed_cert
#print axioms universal_target_cert
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
