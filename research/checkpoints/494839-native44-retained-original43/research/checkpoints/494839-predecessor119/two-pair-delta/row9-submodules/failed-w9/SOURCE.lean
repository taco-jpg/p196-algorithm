import P196.W20ScalarT240.Terminal53ResidualHeavyCover1

/-! Exact final conjunction for original coverB(53,10,4,9,9).
No value is assumed for the sixteen-edge disjunct. -/
namespace W20ScalarT240.Outer53ResidualCover
open CyclicPrefixPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem heavy_53_10_4_9_9_all_b :
    (List.range 19).all
      (fun v => !(cyclicPrefixChainB 20 53 [12,10,4,9,9,v]))=true := by
  decide +kernel

theorem heavy_53_10_4_9_9_cover : coverB 53 10 4 9 9=true :=
  cover_of_twenty_all 53 10 4 9 9 heavy_53_10_4_9_9_all_b

#print axioms heavy_53_10_4_9_9_all_b
#print axioms heavy_53_10_4_9_9_cover
end W20ScalarT240.Outer53ResidualCover
