import P196.W20ScalarT240.Terminal53ResidualFirstLeaf

/-! One exact twenty-edge sub-obligation of the original heavy cover
instance (53,10,4,9,0). It isolates the v=0 term of the original final
conjunction. This source does not infer the sixteen-edge chain's value,
does not assert the complete conjunction, and runs no transition census. -/
namespace W20ScalarT240.Outer53ResidualCover
open CyclicPrefixPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem heavy_53_10_4_9_0_v0 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,0]=false := by
  decide +kernel

#print axioms heavy_53_10_4_9_0_v0
end W20ScalarT240.Outer53ResidualCover
