import CompactVariableRoot
set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
open W20Spatial
open Rec0Rotation.CompactVariableRoot

example (f g A : Bit) (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 x4 : Nat)
    (hn : x4=4+5*A.val+9*g.val) :
    (Step 0 p0 x0 x1 ⟨f.val,0,f.val⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧ Step 2 p2 x2 x3 ⟨1,0,9⟩ ∧
      Step 3 p3 x3 x4 ⟨0,1,0⟩) ↔
    ∃ a b e : Bit, Admissible f a e ∧
      x0=4+5*a.val+9*f.val ∧ x1=4+5*a.val ∧ x2=9 ∧
      x3=tailCoefficient g A b ∧
      p0=⟨e.val,f.val,4+5*a.val-f.val+e.val⟩ ∧
      p1=⟨0,a.val,0⟩ ∧ p2=⟨1,0,tailCoefficient g A b⟩ ∧
      p3=⟨tailLow g A,tailHigh g A b,0⟩ :=
  variable_root_four_steps_iff f g A p0 p1 p2 p3 x0 x1 x2 x3 x4 hn

example (f a b e : Block → Bit)
    (he : ∀ j, Admissible (f j) (a j) (e j)) :
    Link (liftEighty (outerProfile f a b e)) (liftEighty (outerColumn f a b))
      (liftEighty (rootFamily f)) ∧
    rebuild (liftEighty (outerProfile f a b e)) (liftEighty (rootFamily f)) =
      liftEighty (outerColumn f a b) :=
  variable_root_predecessor_construct f a b e he

#print Rec0Rotation.CompactVariableRoot.variable_root_four_steps_iff
#print axioms Rec0Rotation.CompactVariableRoot.variable_root_four_steps_iff
#print Rec0Rotation.CompactVariableRoot.variable_root_predecessor_construct
#print axioms Rec0Rotation.CompactVariableRoot.variable_root_predecessor_construct
