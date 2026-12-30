import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def tail54 (i : Nat) (y : Fin 10) (a : Fin 2) : Nat :=
  (y.val+i)%10+(y.val+a.val)%10

def tail55 (i : Nat) (y : Fin 10) (a c : Fin 2) : Nat :=
  (tail54 i y a+1)%10+(10+(tail54 i y a+c.val)/10)%10

def Middle (y a c : Nat) : Prop :=
  y∈[0,1,2,3,4,5,6,7,8] ∧
  (y=0 → a=1) ∧ (y=2 → a=0) ∧
  (y=4 → a=1 ∧ c=0) ∧ (y=7 → a=1) ∧ (y=8 → a=0)

def Outer (y a c : Nat) : Prop :=
  y∈[5,6,7,9] ∧ (y=6 → a=0) ∧ (y=9 → a=0 ∧ c=0)

theorem middle_selection : ∀ (y : Fin 10) (a c : Fin 2),
    (y.val+a.val)/10=0 →
    tail55 0 y a c∈[0,2,3,4,5,7,8] →
    Middle y.val a.val c.val := by
  unfold Middle tail55 tail54
  decide +kernel

theorem outer_selection : ∀ (y : Fin 10) (a c : Fin 2),
    5≤y.val → (y.val+a.val)/10=0 →
    tail55 1 y a c∈[0,2,3,4,5,7,8] →
    Outer y.val a.val c.val := by
  unfold Outer tail55 tail54
  decide +kernel

theorem low54_ten (j : Fin 3) :
    (10+Terminal56SixSixteenSixteenSeventh.low54five j)/10=1 := by
  unfold Terminal56SixSixteenSixteenSeventh.low54five
  split <;> decide

#print axioms middle_selection
#print axioms outer_selection
#print axioms low54_ten
end W20ScalarT240.Terminal56SixSixteenTwelveSeventh
