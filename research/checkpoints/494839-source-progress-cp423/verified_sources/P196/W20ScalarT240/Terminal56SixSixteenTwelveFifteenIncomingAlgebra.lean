import P196.W20ScalarT240.Terminal56SixSixteenTwelveFourteenClosedAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveFifteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate60 (v d : Nat) :
    ((step 60 [11,14,10,7,9,6,v] d).take 6).getD 5 0=
      v%10+(6+(v+d)/10)%10 := by rfl

theorem incoming_joint (y r u v : Fin 19) (a b c d : Fin 2)
    (gate57 : (y.val+a.val)/10=0)
    (gate59 : (u.val+c.val)/10=1)
    (image58 : r.val=(y.val+1)%10+(y.val+a.val)%10)
    (image59 : u.val=r.val%10+(1+(r.val+b.val)/10)%10)
    (image60 : v.val=u.val%10+(u.val+c.val)%10)
    (image61 : 8=v.val%10+(6+(v.val+d.val)/10)%10) :
    u.val=11 ∧ c.val=0 ∧ v.val=2 ∧ (v.val+d.val)/10=0 ∧
      r.val=9 ∧ b.val=1 ∧ a.val=0 ∧ (y.val=4 ∨ y.val=9) := by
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
  have remSix : (6+(v.val+d.val)/10)%10=6+(v.val+d.val)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [remOne] at image59
  rw [remSix] at image61
  have upperU : u.val≤11 := by omega
  have vCases : v.val=2 ∨ v.val=11 := by
    by_cases small : v.val<10
    · have remainder : v.val%10=v.val := Nat.mod_eq_of_lt small
      rw [remainder] at image61
      have upper : v.val≤2 := by omega
      have quotient : (v.val+d.val)/10=0 := by omega
      exact Or.inl (by omega)
    · have quotient : (v.val+d.val)/10=1 := by omega
      have vquotient : v.val/10=1 := by omega
      exact Or.inr (by omega)
  have uEleven : u.val=11 := by omega
  have cZero : c.val=0 := by omega
  have vTwo : v.val=2 := by omega
  have vPort : (v.val+d.val)/10=0 := by omega
  have rNine : r.val=9 := by omega
  have bOne : b.val=1 := by omega
  have yCases : a.val=0 ∧ (y.val=4 ∨ y.val=9) := by
    by_cases nine : y.val=9
    · exact ⟨by omega,Or.inr nine⟩
    · have ySmall : y.val≤8 := by omega
      have remYOne : (y.val+1)%10=y.val+1 := Nat.mod_eq_of_lt (by omega)
      have remYA : (y.val+a.val)%10=y.val+a.val := Nat.mod_eq_of_lt (by omega)
      rw [remYOne,remYA] at image58
      exact ⟨by omega,Or.inl (by omega)⟩
  exact ⟨uEleven,cZero,vTwo,vPort,rNine,bOne,yCases.1,yCases.2⟩

theorem source56_lower (s r b y : Nat) (hr : r≤18) (hb : b≤1)
    (source : s=7 ∨ s=16)
    (image : y=(r+(s+1)/10)%10+(s+(r+b)/10)%10) :
    6≤y := by
  have quotient : (r+b)/10≤1 := by omega
  rcases source with seven | sixteen
  · rw [seven] at image
    change y=r%10+(7+(r+b)/10)%10 at image
    have remainder : (7+(r+b)/10)%10=7+(r+b)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [remainder] at image
    omega
  · rw [sixteen] at image
    change y=(r+1)%10+(16+(r+b)/10)%10 at image
    have remainder : (16+(r+b)/10)%10=6+(r+b)/10 := by omega
    rw [remainder] at image
    omega

theorem source56_ports (s r b : Nat) (hr : r≤18) (hb : b≤1)
    (source : s=7 ∨ s=16)
    (image : 9=(r+(s+1)/10)%10+(s+(r+b)/10)%10) :
    (r=2 ∧ (r+b)/10=0) ∨ (r=11 ∧ (r+b)/10=1) := by
  have quotient : (r+b)/10≤1 := by omega
  rcases source with seven | sixteen
  · rw [seven] at image
    change 9=r%10+(7+(r+b)/10)%10 at image
    have remainder : (7+(r+b)/10)%10=7+(r+b)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [remainder] at image
    by_cases small : r<10
    · have digit : r%10=r := Nat.mod_eq_of_lt small
      rw [digit] at image
      have upper : r≤2 := by omega
      have qzero : (r+b)/10=0 := by omega
      exact Or.inl ⟨by omega,qzero⟩
    · have qone : (r+b)/10=1 := by omega
      have rquotient : r/10=1 := by omega
      exact Or.inr ⟨by omega,qone⟩
  · rw [sixteen] at image
    change 9=(r+1)%10+(16+(r+b)/10)%10 at image
    have remainder : (16+(r+b)/10)%10=6+(r+b)/10 := by omega
    rw [remainder] at image
    by_cases small : r≤8
    · have digit : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
      rw [digit] at image
      have qzero : (r+b)/10=0 := by omega
      exact Or.inl ⟨by omega,qzero⟩
    · by_cases nine : r=9
      · rw [nine] at image
        omega
      · have qone : (r+b)/10=1 := by omega
        have rquotient : (r+1)/10=1 := by omega
        exact Or.inr ⟨by omega,qone⟩

#print axioms coordinate60
#print axioms incoming_joint
#print axioms source56_lower
#print axioms source56_ports
end W20ScalarT240.Terminal56SixSixteenTwelveFifteenIncoming
