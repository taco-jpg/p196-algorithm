import P196.W20ScalarT240.FourthData

/-! Independent finite checks at one phase; tables and relation are unchanged. -/
namespace W20ScalarT240.FourthCertificates.P11
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem stage0 :
    fourthDomain 1 11 = fourthPrune 0 11 := by
  decide +kernel
#print axioms stage0

private theorem stage1 :
    fourthDomain 2 11 = fourthPrune 1 11 := by
  decide +kernel
#print axioms stage1

private theorem stage2 :
    fourthDomain 3 11 = fourthPrune 2 11 := by
  decide +kernel
#print axioms stage2

private theorem stage3 :
    fourthDomain 4 11 = fourthPrune 3 11 := by
  decide +kernel
#print axioms stage3

private theorem stage4 :
    fourthDomain 5 11 = fourthPrune 4 11 := by
  decide +kernel
#print axioms stage4

private theorem stage5 :
    fourthDomain 6 11 = fourthPrune 5 11 := by
  decide +kernel
#print axioms stage5

private theorem stage6 :
    fourthDomain 7 11 = fourthPrune 6 11 := by
  decide +kernel
#print axioms stage6

private theorem stage7 :
    fourthDomain 8 11 = fourthPrune 7 11 := by
  decide +kernel
#print axioms stage7

theorem prune_checked (k : Fin 8) :
    fourthDomain (k.val+1) 11 = fourthPrune k.val 11 := by
  have hk : k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=5 ∨ k.val=6 ∨ k.val=7 := by omega
  rcases hk with hk|hk|hk|hk|hk|hk|hk|hk
  · simpa only [hk] using stage0
  · simpa only [hk] using stage1
  · simpa only [hk] using stage2
  · simpa only [hk] using stage3
  · simpa only [hk] using stage4
  · simpa only [hk] using stage5
  · simpa only [hk] using stage6
  · simpa only [hk] using stage7

#print axioms prune_checked
end W20ScalarT240.FourthCertificates.P11
