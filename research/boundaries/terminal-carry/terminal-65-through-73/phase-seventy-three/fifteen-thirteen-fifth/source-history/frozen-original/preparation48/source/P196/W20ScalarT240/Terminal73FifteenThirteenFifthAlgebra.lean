import P196.W20ScalarT240.Terminal73FifteenFourthPortsAlgebra

namespace W20ScalarT240.Terminal73FifteenThirteenFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Fin 2) : a.val=0 ∨ a.val=1 := by
  have bound := a.isLt
  omega

def row74 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,15,13,x.val] a.val).take 5

def row75 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 74 (row74 x a) b.val).take 5

def row76 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 75 (row75 x a b) c.val).take 5

def row77 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 76 (row76 x a b c) d.val).take 4

theorem low72_coordinate (u a : Nat) :
    (step 72 [7,13,8,16,15,u] a).getD 4 0=
      (u+1)%10+(15+(u+a)/10)%10 := by
  rfl

theorem high72_coordinate (u a : Nat) :
    (step 72 [7,13,17,7,6,u] a).getD 4 0=
      u%10+(6+(u+a)/10)%10 := by
  rfl

theorem low72_upper (u a : Nat) (hu : u≤18) (ha : a≤1) :
    (step 72 [7,13,8,16,15,u] a).getD 4 0≤15 := by
  rw [low72_coordinate]
  have remainder : (u+1)%10<10 := Nat.mod_lt _ (by decide)
  have quotient : (u+a)/10=0 ∨ (u+a)/10=1 := by omega
  rcases quotient with q0 | q1
  · rw [q0]
    change (u+1)%10+5≤15
    omega
  · rw [q1]
    change (u+1)%10+6≤15
    omega

theorem high72_upper (u a : Nat) (hu : u≤18) (ha : a≤1) :
    (step 72 [7,13,17,7,6,u] a).getD 4 0≤16 := by
  rw [high72_coordinate]
  have remainder : u%10<10 := Nat.mod_lt _ (by decide)
  have quotient : (u+a)/10=0 ∨ (u+a)/10=1 := by omega
  rcases quotient with q0 | q1
  · rw [q0]
    change u%10+6≤16
    omega
  · rw [q1]
    change u%10+7≤16
    omega

theorem nine_source_bit (a : Nat) (ha : a≤1)
    (gate : (9+a)/10=1) : a=1 := by
  omega

theorem nine_row74 :
    row74 (9 : Fin 19) (1 : Fin 2)=[4,6,12,8,0] := by
  rfl

theorem nine_row75 (b : Fin 2) :
    row75 (9 : Fin 19) (1 : Fin 2) b=[10,10,9,11,8] := by
  unfold row75
  rw [nine_row74]
  rcases bit_cases b with h | h <;> simp only [h] <;> rfl

theorem nine_row76 (b c : Fin 2) :
    row76 (9 : Fin 19) (1 : Fin 2) b c=[1,2,0,3,17+c.val] := by
  unfold row76
  rw [nine_row75]
  rcases bit_cases c with h | h <;> simp only [h] <;> rfl

theorem nine_row77 (b c d : Fin 2) :
    row77 (9 : Fin 19) (1 : Fin 2) b c d=[3,2,3,11+c.val] := by
  unfold row77
  rw [nine_row76]
  rcases bit_cases c with hc | hc <;>
    rcases bit_cases d with hd | hd <;>
    simp only [hc,hd] <;> rfl

theorem later_zero (c e f g : Nat)
    (ports : Terminal73FifteenFourthPorts.LaterPorts c e f g)
    (zero : c=0) : e=0 := by
  rcases ports with ⟨c0,e0,g0⟩ | ⟨c1,e0,g1⟩ | ⟨c1,e1,f1,g1⟩
  · exact e0
  · omega
  · omega

#print axioms low72_coordinate
#print axioms high72_coordinate
#print axioms low72_upper
#print axioms high72_upper
#print axioms nine_source_bit
#print axioms nine_row74
#print axioms nine_row75
#print axioms nine_row76
#print axioms nine_row77
#print axioms later_zero
end W20ScalarT240.Terminal73FifteenThirteenFifth
