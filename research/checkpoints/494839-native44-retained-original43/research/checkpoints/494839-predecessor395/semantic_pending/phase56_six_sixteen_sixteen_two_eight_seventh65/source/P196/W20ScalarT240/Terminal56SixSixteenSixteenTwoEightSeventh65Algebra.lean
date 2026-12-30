import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSeventh65
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Port (f a c e : Nat) : Prop :=
  (f=0 ∧ a=1 ∧ (c=1 ∨ e=1)) ∨ f=1

theorem four_rows (f a b c d : Fin 2) :
    (step 61 [7,6,8,14,8,8,7,7+f.val] a.val).take 8=
      [15,12,17,8,17,16,14,14+2*f.val+a.val] ∧
    (step 62 [15,12,17,8,17,16,14,14+2*f.val+a.val] b.val).take 8=
      [7,9,11,16,16,15,12,10+2*f.val+a.val] ∧
    (step 63 [7,9,11,16,16,15,12,10+2*f.val+a.val] c.val).take 8=
      [15,9,3,14,14,12,6,1+4*f.val+2*a.val+c.val] ∧
    (step 64 [15,9,3,14,14,12,6,1+4*f.val+2*a.val+c.val] d.val).take 7=
      [5,13,8,10,8,9,7+4*f.val+2*a.val+c.val] := by
  revert f a b c d
  decide +kernel

theorem old_cuts (f a b c d : Fin 2) :
    (14+2*f.val+a.val+b.val)/10=1 ∧
      (1+4*f.val+2*a.val+c.val+d.val)/10=0 := by
  have hf := f.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  omega

theorem selected (f a c e : Fin 2)
    (gate : (7+4*f.val+2*a.val+c.val+e.val)/10=1) :
    Port f.val a.val c.val e.val := by
  have hf := f.isLt
  have ha := a.isLt
  have hc := c.isLt
  have he := e.isLt
  unfold Port
  omega

theorem value_bounds (f a c e : Fin 2)
    (port : Port f.val a.val c.val e.val) :
    9≤7+4*f.val+2*a.val+c.val ∧ 7+4*f.val+2*a.val+c.val≤14 := by
  have hf := f.isLt
  have ha := a.isLt
  have hc := c.isLt
  have he := e.isLt
  unfold Port at port
  omega

#print axioms four_rows
#print axioms old_cuts
#print axioms selected
#print axioms value_bounds
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightSeventh65
