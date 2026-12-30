import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61FourteenEightLowSixths
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem low_sixth_ports (r s t u z A B C D : Nat)
    (hA : A≤1) (hB : B≤1) (hC : C≤1) (hD : D≤1)
    (source : r=1 ∨ r=5 ∨ r=6)
    (image62 : s=r%10+(r+A)%10)
    (image63 : t=(s+1)%10+(17+(s+B)/10)%10)
    (cut63 : (t+C)/10=1)
    (image64 : u=(t+1)%10+(t+C)%10)
    (image65 : z=(u+1)%10+4+(u+D)/10)
    (selected65 : z∈[6,7,8]) :
    1≤u ∧ u≤3 ∧ z=u+5 ∧
      (r=5 → A=1) ∧ (r=6 → A=0 ∧ C=0 ∧ u=3) := by
  have zb : 6≤z ∧ z≤8 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected65
    omega
  have rb : r≤6 := by omega
  have mr : r%10=r := Nat.mod_eq_of_lt (by omega)
  have mra : (r+A)%10=r+A := Nat.mod_eq_of_lt (by omega)
  rw [mr,mra] at image62
  rcases source with one | five | six
  · have sb : 2≤s ∧ s≤3 := by omega
    have ms : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
    have ds : (s+B)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [ms,ds] at image63
    change t=s+1+7 at image63
    have tb : 10≤t ∧ t≤11 := by omega
    have mt : (t+1)%10=t+1-10 := by omega
    have mtc : (t+C)%10=t+C-10 := by omega
    rw [mt,mtc] at image64
    have ub : 1≤u ∧ u≤4 := by omega
    have mu : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    have du : (u+D)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [mu,du] at image65
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  · have sb : 10≤s ∧ s≤11 := by omega
    have ms : (s+1)%10=s+1-10 := by omega
    have ds : (s+B)/10=1 := by omega
    rw [ms,ds] at image63
    change t=(s+1-10)+8 at image63
    have aone : A=1 := by
      by_cases h : A=1
      · exact h
      · have azero : A=0 := by omega
        have t9 : t=9 := by omega
        have c1 : C=1 := by omega
        rw [t9,c1] at image64
        change u=0 at image64
        rw [image64] at image65
        have dd : (0+D)/10=0 := Nat.div_eq_of_lt (by omega)
        rw [dd] at image65
        change z=5 at image65
        omega
    have t10 : t=10 := by omega
    have mtc : (10+C)%10=C := by omega
    rw [t10,mtc] at image64
    change u=1+C at image64
    have ub : 1≤u ∧ u≤2 := by omega
    have mu : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    have du : (u+D)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [mu,du] at image65
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  · have sb : 12≤s ∧ s≤13 := by omega
    have ms : (s+1)%10=s+1-10 := by omega
    have ds : (s+B)/10=1 := by omega
    rw [ms,ds] at image63
    change t=(s+1-10)+8 at image63
    have tb : 11≤t ∧ t≤12 := by omega
    have mt : (t+1)%10=t+1-10 := by omega
    have mtc : (t+C)%10=t+C-10 := by omega
    rw [mt,mtc] at image64
    have ub : 3≤u ∧ u≤6 := by omega
    have mu : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    have du : (u+D)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [mu,du] at image65
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem moving64_sixth_image (u v E : Nat) :
    ((step 64 [15,9,3,14,14,u,v] E).take 6).getD 5 0=
      (v+(u+1)/10)%10+(u+(v+E)/10)%10 := by rfl

theorem moving64_sixth_upper (u v E : Nat)
    (hu : u≤3) (hv : v≤18) (hE : E≤1) :
    (v+(u+1)/10)%10+(u+(v+E)/10)%10≤10+u := by
  have quotient : (v+E)/10≤1 := by omega
  have high : (u+(v+E)/10)%10=u+(v+E)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [high]
  have low := Nat.mod_lt (v+(u+1)/10) (by decide : 0<10)
  omega

#print axioms low_sixth_ports
#print axioms moving64_sixth_image
#print axioms moving64_sixth_upper
end W20ScalarT240.Terminal61FourteenEightLowSixths
