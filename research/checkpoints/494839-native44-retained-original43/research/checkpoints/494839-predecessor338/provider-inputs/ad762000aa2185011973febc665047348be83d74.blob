import P196.W20ScalarT240.Terminal17HighSixthAlgebra
namespace W20ScalarT240.Terminal17SixteenSixthFuture
open ExceptionalPrefix Terminal76Boundary Terminal17HighSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def xChoice (j : Fin 2) : Fin 19 := if j.val=0 then 0 else 5
def aChoice (j : Fin 2) : Fin 2 := if j.val=0 then 1 else 0

def Result (j : Fin 2) (b c d e f : Fin 2) : Prop :=
  c.val=0 ∧ e.val=0 ∧ f.val=0 ∧
  row19 4 (xChoice j) (aChoice j) b=[6,7,14,11,7,6] ∧
  row20 4 (xChoice j) (aChoice j) b c=[12,15,9,3,15,12] ∧
  row21 4 (xChoice j) (aChoice j) b c d=[9,5,13,9,9] ∧
  row22 4 (xChoice j) (aChoice j) b c d e=[18,11,6,9,9]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j : Fin 2) (b c d e f : Fin 2) :
    Decidable (Result j b c d e f) := by
  unfold Result
  infer_instance

def Gate (j : Fin 2) (b c d e f : Fin 2) : Prop :=
  Terminal21ThirteenLowFourth.FourthCover
    ((row21 4 (xChoice j) (aChoice j) b c d).getD 3 0)
    (((row21 4 (xChoice j) (aChoice j) b c d).getD 4 0+e.val)/10) →
  (((row21 4 (xChoice j) (aChoice j) b c d).getD 3 0=4 ∨
    (row21 4 (xChoice j) (aChoice j) b c d).getD 3 0=9) →
    ((row22 4 (xChoice j) (aChoice j) b c d e).getD 4 0+f.val)/10=0) →
  Result j b c d e f

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j : Fin 2) (b c d e f : Fin 2) :
    Decidable (Gate j b c d e f) := by
  unfold Gate Terminal21ThirteenLowFourth.FourthCover
  infer_instance

theorem certificate : ∀ j b c d e f : Fin 2, Gate j b c d e f := by
  decide +kernel

theorem index_sixteen : ∀ j : Fin 5, sourceFifth j=16 → j=4 := by
  decide +kernel

theorem final_trace : ∀ g h : Fin 2,
    (step 22 [18,11,6,9,9] 0).take 5=[16,11,8,15,18] ∧
    (step 23 [16,11,8,15,18] g.val).take 5=[14,3,18,11,17+g.val] ∧
    (step 24 [14,3,18,11,17+g.val] h.val).take 4=[8,12,11,10+g.val] := by
  decide +kernel

#print axioms certificate
#print axioms index_sixteen
#print axioms final_trace
end W20ScalarT240.Terminal17SixteenSixthFuture
