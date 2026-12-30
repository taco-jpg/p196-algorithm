import P196.W20ScalarT240.Terminal56SixSixteenTwelveExact57Algebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate57 (y a : Nat) :
    ((step 57 [8,9,7,8,10,10,y] a).take 7).getD 6 0=
      (y+1)%10+(y+a)%10 := by rfl

theorem coordinate58 (r b : Nat) :
    ((step 58 [16,18,14,17,1,2,r] b).take 7).getD 6 0=
      r%10+(2+(r+b)/10)%10 := by rfl

theorem coordinate59 (u c : Nat) :
    ((step 59 [15,16,14,13,9,3,u] c).take 7).getD 6 0=
      u%10+(u+c)%10 := by rfl

theorem coordinate60 (v d : Nat) :
    ((step 60 [11,14,10,7,9,7,v] d).take 6).getD 5 0=
      v%10+(7+(v+d)/10)%10 := by rfl

theorem incoming_joint (y r u v : Fin 19) (a b c d : Fin 2)
    (gate57 : (y.val+a.val)/10=1)
    (gate59 : (u.val+c.val)/10=0)
    (image58 : r.val=(y.val+1)%10+(y.val+a.val)%10)
    (image59 : u.val=r.val%10+(2+(r.val+b.val)/10)%10)
    (image60 : v.val=u.val%10+(u.val+c.val)%10)
    (image61 : 8=v.val%10+(7+(v.val+d.val)/10)%10) :
    u.val=5 ∧ c.val=0 ∧ v.val=10 ∧ (v.val+d.val)/10=1 ∧
      ((y.val=11 ∧ a.val=0 ∧ r.val=3 ∧ (r.val+b.val)/10=0) ∨
       (y.val=15 ∧ a.val=1 ∧ r.val=12 ∧ (r.val+b.val)/10=1)) := by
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
  have remTwo : (2+(r.val+b.val)/10)%10=2+(r.val+b.val)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have remSeven : (7+(v.val+d.val)/10)%10=7+(v.val+d.val)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [remTwo] at image59
  rw [remSeven] at image61
  have lowerU : 2≤u.val := by omega
  have remU : u.val%10=u.val := Nat.mod_eq_of_lt (by omega)
  have remUC : (u.val+c.val)%10=u.val+c.val := Nat.mod_eq_of_lt (by omega)
  rw [remU,remUC] at image60
  have vTen : v.val=10 := by
    have quotientCases : (v.val+d.val)/10=0 ∨ (v.val+d.val)/10=1 := by omega
    rcases quotientCases with zero | one
    · have small : v.val<10 := by omega
      rw [zero,Nat.mod_eq_of_lt small] at image61
      omega
    · have notNine : v.val≠9 := by
        intro nine
        rw [one,nine] at image61
        omega
      have large : 10≤v.val := by omega
      have remainder : v.val%10=v.val-10 := by omega
      rw [one,remainder] at image61
      omega
  have uFive : u.val=5 := by omega
  have cZero : c.val=0 := by omega
  have vPort : (v.val+d.val)/10=1 := by omega
  have rCases : (r.val=3 ∧ (r.val+b.val)/10=0) ∨
      (r.val=12 ∧ (r.val+b.val)/10=1) := by
    have quotientCases : (r.val+b.val)/10=0 ∨ (r.val+b.val)/10=1 := by omega
    rcases quotientCases with zero | one
    · left
      have small : r.val<10 := by omega
      rw [zero,Nat.mod_eq_of_lt small] at image59
      exact ⟨by omega,zero⟩
    · right
      have notNine : r.val≠9 := by
        intro nine
        rw [one,nine] at image59
        omega
      have large : 10≤r.val := by omega
      have remainder : r.val%10=r.val-10 := by omega
      rw [one,remainder] at image59
      exact ⟨by omega,one⟩
  have yNotNine : y.val≠9 := by
    intro nine
    have aOne : a.val=1 := by omega
    rw [nine,aOne] at image58
    change r.val=0 at image58
    omega
  have yTen : 10≤y.val := by omega
  have remYOne : (y.val+1)%10=y.val+1-10 := by omega
  have remYA : (y.val+a.val)%10=y.val+a.val-10 := by omega
  rw [remYOne,remYA] at image58
  refine ⟨uFive,cZero,vTen,vPort,?_⟩
  rcases rCases with three | twelve
  · exact Or.inl ⟨by omega,by omega,three.1,three.2⟩
  · exact Or.inr ⟨by omega,by omega,twelve.1,twelve.2⟩

#print axioms coordinate57
#print axioms coordinate58
#print axioms coordinate59
#print axioms coordinate60
#print axioms incoming_joint
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenIncoming
