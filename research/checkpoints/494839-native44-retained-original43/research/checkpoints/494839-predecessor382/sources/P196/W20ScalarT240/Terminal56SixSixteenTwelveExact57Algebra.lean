import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Algebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveExact57
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (c : Fin 2) : List Nat :=
  (step 57 [8,9,7,8,10,10] c.val).take 6

def row59 (c d : Fin 2) : List Nat :=
  (step 58 (row58 c) d.val).take 6

def row60 (c d e : Fin 2) : List Nat :=
  (step 59 (row59 c d) e.val).take 6

def row61 (c d e f : Fin 2) : List Nat :=
  (step 60 (row60 c d e) f.val).take 5

theorem exact_trace (c d e f : Fin 2) :
    row58 c=[16,18,14,17,1,1+c.val] ∧
    row59 c d=[15,16,14,13,9,2+c.val] ∧
    row60 c d e=[11,14,10,7,9,5+2*c.val+e.val] ∧
    row61 c d e f=[7,6,8,16,14+2*c.val+e.val] := by
  have all : ∀ c d e f : Fin 2,
      row58 c=[16,18,14,17,1,1+c.val] ∧
      row59 c d=[15,16,14,13,9,2+c.val] ∧
      row60 c d e=[11,14,10,7,9,5+2*c.val+e.val] ∧
      row61 c d e f=[7,6,8,16,14+2*c.val+e.val] := by
    decide +kernel
  exact all c d e f

theorem internal_cuts (c e f : Fin 2) :
    (10+c.val)/10=1 ∧
    (2+c.val+e.val)/10=0 ∧
    (5+2*c.val+e.val+f.val)/10=0 := by
  have hc := c.isLt
  have he := e.isLt
  have hf := f.isLt
  omega

theorem surviving_ports (c e : Fin 2)
    (notSeventeen : 14+2*c.val+e.val≠17) :
    (c.val=0 ∧ e.val=0 ∧ 14+2*c.val+e.val=14) ∨
    (c.val=0 ∧ e.val=1 ∧ 14+2*c.val+e.val=15) ∨
    (c.val=1 ∧ e.val=0 ∧ 14+2*c.val+e.val=16) := by
  have hc := c.isLt
  have he := e.isLt
  omega

#print axioms exact_trace
#print axioms internal_cuts
#print axioms surviving_ports
end W20ScalarT240.Terminal56SixSixteenTwelveExact57
