import P196.W20ScalarT240.Terminal53ResidualHeavyCover0

/-! A direct proof of the original final Boolean conjunction at w=1.
The generic reconstruction leaves the sixteen-edge disjunct uninterpreted.
The preceding w=0 result and all successful rows remain imported originals. -/
namespace W20ScalarT240.Outer53ResidualCover
open CyclicPrefixPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem cover_of_twenty_all (t y z x w : Nat)
    (ha : (List.range 19).all
      (fun v => !(cyclicPrefixChainB 20 t [12,y,z,x,w,v]))=true) :
    coverB t y z x w=true := by
  simp [coverB,ha]

theorem heavy_53_10_4_9_1_all_b :
    (List.range 19).all
      (fun v => !(cyclicPrefixChainB 20 53 [12,10,4,9,1,v]))=true := by
  decide +kernel

theorem heavy_53_10_4_9_1_cover : coverB 53 10 4 9 1=true :=
  cover_of_twenty_all 53 10 4 9 1 heavy_53_10_4_9_1_all_b

#print axioms cover_of_twenty_all
#print axioms heavy_53_10_4_9_1_all_b
#print axioms heavy_53_10_4_9_1_cover
end W20ScalarT240.Outer53ResidualCover
