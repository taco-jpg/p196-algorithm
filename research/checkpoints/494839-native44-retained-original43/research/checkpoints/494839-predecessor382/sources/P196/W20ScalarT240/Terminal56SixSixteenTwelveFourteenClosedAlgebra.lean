import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenIncomingAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveFourteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate58 (r b : Nat) :
    ((step 58 [16,18,14,17,1,1,r] b).take 7).getD 6 0=
      r%10+(1+(r+b)/10)%10 := by rfl

theorem coordinate59 (u c : Nat) :
    ((step 59 [15,16,14,13,9,2,u] c).take 7).getD 6 0=
      u%10+(u+c)%10 := by rfl

theorem coordinate60 (v d : Nat) :
    ((step 60 [11,14,10,7,9,5,v] d).take 6).getD 5 0=
      v%10+(5+(v+d)/10)%10 := by rfl

theorem incoming_joint (y r u v : Fin 19) (a b c d : Fin 2) (w : Nat)
    (gate57 : (y.val+a.val)/10=0)
    (gate59 : (u.val+c.val)/10=0)
    (image58 : r.val=(y.val+1)%10+(y.val+a.val)%10)
    (image59 : u.val=r.val%10+(1+(r.val+b.val)/10)%10)
    (image60 : v.val=u.val%10+(u.val+c.val)%10)
    (image61 : w=v.val%10+(5+(v.val+d.val)/10)%10)
    (cover61 : w=5 ∨ w=6) :
    (y.val=1 ∧ a.val=1) ∨ (y.val=6 ∧ a.val=0) := by
  have hy := y.isLt
  have hr := r.isLt
  have hu := u.isLt
  have hv := v.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have qr : (r.val+b.val)/10≤1 := by omega
  have qv : (v.val+d.val)/10≤1 := by omega
  have remOne : (1+(r.val+b.val)/10)%10=1+(r.val+b.val)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have remFive : (5+(v.val+d.val)/10)%10=5+(v.val+d.val)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [remOne] at image59
  rw [remFive] at image61
  have lowerU : 1≤u.val := by omega
  have remU : u.val%10=u.val := Nat.mod_eq_of_lt (by omega)
  have remUC : (u.val+c.val)%10=u.val+c.val := Nat.mod_eq_of_lt (by omega)
  rw [remU,remUC] at image60
  have vTen : v.val=10 := by rcases cover61 with h | h <;> omega
  have uFive : u.val=5 := by omega
  have rCases : (r.val=4 ∧ (r.val+b.val)/10=0) ∨
      (r.val=13 ∧ (r.val+b.val)/10=1) := by omega
  have yNotNine : y.val≠9 := by
    intro nine
    have aZero : a.val=0 := by omega
    rw [nine,aZero] at image58
    change r.val=9 at image58
    omega
  have ySmall : y.val≤8 := by omega
  have remYOne : (y.val+1)%10=y.val+1 := Nat.mod_eq_of_lt (by omega)
  have remYA : (y.val+a.val)%10=y.val+a.val := Nat.mod_eq_of_lt (by omega)
  rw [remYOne,remYA] at image58
  rcases rCases with four | thirteen
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem row56_three_one :
    Terminal56SixSixteenTwelveHigh61.row56 3 1=[14,12,6,10,16,12,7] := by rfl

theorem row56_eight_zero :
    Terminal56SixSixteenTwelveHigh61.row56 8 0=[14,12,6,10,16,12,16] := by rfl

theorem coordinate56 (s r b : Nat) :
    ((step 56 [14,12,6,10,16,12,s,r] b).take 7).getD 6 0=
      (r+(s+1)/10)%10+(s+(r+b)/10)%10 := by rfl

theorem source56_ports (s r b y A : Nat) (hr : r≤18) (hb : b≤1)
    (source : s=7 ∨ s=16)
    (target : (y=1 ∧ A=1) ∨ (y=6 ∧ A=0))
    (image : y=(r+(s+1)/10)%10+(s+(r+b)/10)%10) :
    s=16 ∧ r=9 ∧ b=0 ∧ A=0 := by
  have quotient : (r+b)/10≤1 := by omega
  rcases source with seven | sixteen
  · rw [seven] at image
    change y=r%10+(7+(r+b)/10)%10 at image
    have remSeven : (7+(r+b)/10)%10=7+(r+b)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [remSeven] at image
    rcases target with one | six <;> omega
  · rw [sixteen] at image
    change y=(r+1)%10+(16+(r+b)/10)%10 at image
    have remSixteen : (16+(r+b)/10)%10=6+(r+b)/10 := by omega
    rw [remSixteen] at image
    rcases target with one | six
    · omega
    · have portZero : (r+b)/10=0 := by omega
      have rNine : r=9 := by omega
      exact ⟨sixteen,rNine,by omega,six.2⟩

theorem low56_literal :
    (norm [14,12,6,10,16,12,16,9] (leftLow 56 (cut 56))).2=1 := by rfl

#print axioms coordinate58
#print axioms coordinate59
#print axioms coordinate60
#print axioms incoming_joint
#print axioms row56_three_one
#print axioms row56_eight_zero
#print axioms coordinate56
#print axioms source56_ports
#print axioms low56_literal
end W20ScalarT240.Terminal56SixSixteenTwelveFourteenClosed
