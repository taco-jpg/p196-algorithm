import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneNinthAlgebra
import P196.W20ScalarT240.Terminal61FourteenEightOneSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoOneSeventhEightClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem nine_late_small : ∀ d e f g h : Fin 2,
    (Terminal56SixSixteenSixteenTwoOneNinth.row61 9 1 d e f g h).getD 6 0≤7 := by
  decide +kernel

theorem ten_late_eight : ∀ d e f g h : Fin 2,
    (Terminal56SixSixteenSixteenTwoOneNinth.row61 10 0 d e f g h).getD 6 0=8 →
    e.val=0 ∧ g.val=0 ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row56 10 0=[14,12,6,10,16,16,5,1,1] ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row57 10 0 d=[8,9,7,8,14,12,6,2] ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row58 10 0 d e=[16,18,14,17,9,5,13,4] ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row59 10 0 d e f=[15,16,14,13,7,15,9,8] ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row60 10 0 d e f g=[11,14,10,7,16,10,9,17] := by
  decide +kernel

theorem eight_future_zero : ∀ a b c : Fin 2,
    ((Terminal61FourteenEightOneSeventh.row63 8 a b).getD 6 0+c.val)/10=0 →
    a.val=0 ∧ c.val=0 := by
  decide +kernel

theorem coordinate58 (r a : Nat) :
    ((step 57 [8,9,7,8,14,12,6,2,r] a).take 9).getD 8 0=
      r%10+(r+a)%10 := by rfl

theorem coordinate59 (u b : Nat) :
    ((step 58 [16,18,14,17,9,5,13,4,u] b).take 9).getD 8 0=
      u%10+(4+(u+b)/10)%10 := by rfl

theorem coordinate60 (v c : Nat) :
    ((step 59 [15,16,14,13,7,15,9,8,v] c).take 9).getD 8 0=
      v%10+(v+c)%10 := by rfl

theorem coordinate61 (w d : Nat) :
    ((step 60 [11,14,10,7,16,10,9,17,w] d).take 8).getD 7 0=
      (w+1)%10+(17+(w+d)/10)%10 := by rfl

theorem middle_lower (u b : Nat) (hu0 : 2≤u) (hu1 : u≤18) (hb : b≤1) :
    5≤u%10+(4+(u+b)/10)%10 := by
  have qb : (u+b)/10≤1 := by omega
  have hm : (4+(u+b)/10)%10=4+(u+b)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm]
  by_cases small : u<10
  · rw [Nat.mod_eq_of_lt small]
    omega
  · have quotient : (u+b)/10=1 := by omega
    have digit : u%10=u-10 := by omega
    rw [quotient,digit]
    omega

theorem last_lower (v c d : Nat) (hv : 5≤v) (hc : c≤1) (hd : d≤1)
    (zero : v+c≤9) :
    9≤(2*v+c+1)%10+(17+(2*v+c+d)/10)%10 := by
  have lower : 10≤2*v+c := by omega
  have upper : 2*v+c≤18 := by omega
  have quotient : (2*v+c+d)/10=1 := by omega
  have digit : (2*v+c+1)%10=2*v+c-9 := by omega
  rw [quotient,digit]
  change 9≤(2*v+c-9)+8
  omega

theorem row62_nine :
    (step 61 [7,6,8,14,8,1,8,9] 0).take 8=[15,12,17,8,17,2,16,18] := by
  decide +kernel

theorem row63_sixteen : ∀ b : Fin 2,
    ((step 62 [15,12,17,8,17,2,16,18] b.val).take 8).getD 7 0=16 := by
  decide +kernel

#print axioms nine_late_small
#print axioms ten_late_eight
#print axioms eight_future_zero
#print axioms middle_lower
#print axioms last_lower
#print axioms row62_nine
#print axioms row63_sixteen
end W20ScalarT240.Terminal56SixSixteenSixteenTwoOneSeventhEightClosed
