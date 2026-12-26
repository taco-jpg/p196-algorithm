import P196.Boundaries.Scalar240.FourthColumn.FourthData

/-! Independent finite checks at one phase; tables and relation are unchanged. -/
namespace W20ScalarT240.FourthCertificates.P10
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem stage0 :
    fourthDomain 1 10 = fourthPrune 0 10 := by
  decide +kernel
#print axioms stage0

private theorem stage1 :
    fourthDomain 2 10 = fourthPrune 1 10 := by
  decide +kernel
#print axioms stage1

private theorem stage2 :
    fourthDomain 3 10 = fourthPrune 2 10 := by
  decide +kernel
#print axioms stage2

private theorem stage3 :
    fourthDomain 4 10 = fourthPrune 3 10 := by
  decide +kernel
#print axioms stage3

private theorem stage4 :
    fourthDomain 5 10 = fourthPrune 4 10 := by
  decide +kernel
#print axioms stage4

private theorem stage5 :
    fourthDomain 6 10 = fourthPrune 5 10 := by
  decide +kernel
#print axioms stage5

private theorem stage6 :
    fourthDomain 7 10 = fourthPrune 6 10 := by
  decide +kernel
#print axioms stage6

private theorem stage7 :
    fourthDomain 8 10 = fourthPrune 7 10 := by
  decide +kernel
#print axioms stage7

theorem prune_checked (k : Fin 8) :
    fourthDomain (k.val+1) 10 = fourthPrune k.val 10 := by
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
end W20ScalarT240.FourthCertificates.P10
