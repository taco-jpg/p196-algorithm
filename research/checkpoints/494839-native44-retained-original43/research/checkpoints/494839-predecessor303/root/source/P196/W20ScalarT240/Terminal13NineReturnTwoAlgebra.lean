import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13NineReturnTwo
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def mode (a c : Fin 2) : Fin 2 := if a=1 ∧ c=1 then 1 else 0

def eighth21 (a c d : Fin 2) : Nat :=
  if a.val=0 then 11+c.val else if c.val=0 then 12+d.val else 4

def row18 (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,16,16,8,11,7] a.val).take 9
def row19 (a b : Fin 2) : List Nat := (step 18 (row18 a) b.val).take 9
def row20 (a b c : Fin 2) : List Nat := (step 19 (row19 a b) c.val).take 9
def row21 (a b c d : Fin 2) : List Nat := (step 20 (row20 a b c) d.val).take 8

theorem early_rows : ∀ a b c d : Fin 2,
    row18 a=[1,15,12,17,13,13,18,2,15+a.val] ∧
    row19 a b=[6,7,9,11,12,8,13,11,8+a.val] ∧
    row20 a b c=[12,15,9,3,5,18,7,3+(mode a c).val,
      if a.val=0 then 17+c.val else if c.val=0 then 9 else 0] ∧
    row21 a b c d=[9,5,13,8,14,16,10+(mode a c).val,eighth21 a c d] := by
  decide +kernel

theorem mode_cut : ∀ a c : Fin 2,
    (8+a.val+c.val)/10=(mode a c).val := by
  decide +kernel

theorem eighth_cut : ∀ a c d h : Fin 2,
    (eighth21 a c d+h.val)/10=1-(mode a c).val := by
  decide +kernel

theorem seventh_cut : ∀ m : Fin 2, (10+m.val+(1-m.val))/10=1 := by
  decide +kernel

def row22 (m : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,10+m.val] (1-m.val)).take 7
def row23 (m f : Fin 2) : List Nat := (step 22 (row22 m) f.val).take 7
def row24 (m f g : Fin 2) : List Nat := (step 23 (row23 m f) g.val).take 7
def row25 (m f g h : Fin 2) : List Nat := (step 24 (row24 m f g) h.val).take 6

theorem late_rows : ∀ m f g h : Fin 2,
    row22 m=[18,11,6,18,9,14,2+m.val] ∧
    row23 m f=[16,11,8,15,9,5,7+m.val] ∧
    row24 m f g=[14,3,18,10,9,11,14+2*m.val+g.val] ∧
    row25 m f g h=[8,12,10,1,2,7+2*m.val+g.val] := by
  decide +kernel

theorem late_cuts : ∀ m f g h : Fin 2,
    ((row22 m).getD 6 0+f.val)/10=0 ∧
    ((row23 m f).getD 6 0+g.val)/10=0 ∧
    ((row24 m f g).getD 6 0+h.val)/10=1 := by
  decide +kernel

theorem sixth_values : ∀ m g : Fin 2,
    7+2*m.val+g.val=7 ∨ 7+2*m.val+g.val=8 ∨
    7+2*m.val+g.val=9 ∨ 7+2*m.val+g.val=10 := by
  decide +kernel

#print axioms early_rows
#print axioms mode_cut
#print axioms eighth_cut
#print axioms seventh_cut
#print axioms late_rows
#print axioms late_cuts
#print axioms sixth_values
end W20ScalarT240.Terminal13NineReturnTwo
