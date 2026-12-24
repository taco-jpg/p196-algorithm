import P196.NeutralNineCap.TransparentFour

/-! The complete transparent-port interface transported across four real
edges. No closure is imposed here; the output word remains independent.
The abstract affine-period theorem is supplied separately by its owner. -/
namespace NeutralNineCap.TransparentBlock
open NeutralNineCap.TransparentFour
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The open four-edge converter has affine mass map7s+2 modulo9.
All five words are independent, and every complete port premise is kept. -/
theorem transparent_four_step_mass
    (W0 W1 W2 W3 W4 : List Nat)
    (h0 : TransparentStep 1 1 1 W0 W1)
    (h1 : TransparentStep 0 0 0 W1 W2)
    (h2 : TransparentStep 1 1 0 W2 W3)
    (h3 : TransparentStep 0 0 1 W3 W4) :
    W4.sum%9=(7*W0.sum+2)%9 := by
  have hm0 := transparent_step_mass 1 1 1 W0 W1 h0
  have hm1 := transparent_step_mass 0 0 0 W1 W2 h1
  have hm2 := transparent_step_mass 1 1 0 W2 W3 h2
  have hm3 := transparent_step_mass 0 0 1 W3 W4 h3
  omega

#print axioms transparent_four_step_mass
end NeutralNineCap.TransparentBlock
