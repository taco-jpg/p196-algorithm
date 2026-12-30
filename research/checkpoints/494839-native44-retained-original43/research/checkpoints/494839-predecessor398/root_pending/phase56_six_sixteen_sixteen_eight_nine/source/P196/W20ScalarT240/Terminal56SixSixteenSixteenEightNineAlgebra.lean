import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightBackwardAlgebra
import P196.W20ScalarT240.Terminal61FourteenSixZeroProfileAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightNine
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem ninth54 (n x u v : Nat) (hn : n≤18) (hu : u≤1) (hv : v≤1)
    (link54 : 1=(n+u)/10) (link55 : 1=(x+v)/10)
    (image : x=(n+1)%10) :
    n=18 ∧ x=9 ∧ v=1 := by
  omega

def row55 : List Nat := [7,6,3,5,8,8,8,5,9]
def row56 : List Nat := (step 55 row55 1).take 9
def row57 (b : Fin 2) : List Nat := (step 56 row56 b.val).take 8
def row58 (b c : Fin 2) : List Nat := (step 57 (row57 b) c.val).take 8
def row59 (b c d : Fin 2) : List Nat := (step 58 (row58 b c) d.val).take 8
def row60 (b c d e : Fin 2) : List Nat :=
  (step 59 (row59 b c d) e.val).take 8
def row61 (b c d e f : Fin 2) : List Nat :=
  (step 60 (row60 b c d e) f.val).take 7

theorem row56_literal : row56=[14,12,6,10,16,16,16,11,9] := by rfl

theorem rows57_60_literal : ∀ b c d e : Fin 2,
    row57 b=[8,9,7,8,14,14,9,1+b.val] ∧
    row58 b c=[16,18,14,17,9,9,9,3+2*b.val+c.val] ∧
    row59 b c d=[15,16,14,13,7,9,9,13+2*b.val+c.val] ∧
    row60 b c d e=[11,14,10,7,15,9,9,6+4*b.val+2*c.val+e.val] := by
  decide +kernel

theorem later_seventh : ∀ b c d e f : Fin 2,
    1=((row60 b c d e).getD 7 0+f.val)/10 →
    (row61 b c d e f).getD 6 0≤4 := by
  decide +kernel

theorem zero_selects_six (a c x : Nat)
    (joint : Terminal61FourteenSixZeroProfile.Joint a c x) (ha : a=0) :
    c=1 ∧ x=6 := by
  unfold Terminal61FourteenSixZeroProfile.Joint at joint
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at joint
  omega

#print axioms ninth54
#print axioms row56_literal
#print axioms rows57_60_literal
#print axioms later_seventh
#print axioms zero_selects_six
end W20ScalarT240.Terminal56SixSixteenSixteenEightNine
