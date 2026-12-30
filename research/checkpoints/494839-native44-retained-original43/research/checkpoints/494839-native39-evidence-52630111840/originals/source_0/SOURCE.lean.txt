import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenSevenEighth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem seventh54_values (j x y A b t p C : Nat) (hb : b≤1) (hp : p=7)
    (selected :
      ((j=0 ∨ j=2) ∧
        ((x=11 ∧ Terminal56SixSixteenSixteenSeventh.OuterEleven y A b t p C) ∨
         (x=16 ∧ Terminal56SixSixteenSixteenSeventh.OuterSixteen y A b t p C))) ∨
      (j=1 ∧ x=6 ∧ Terminal56SixSixteenSixteenSeventh.Middle y A b t p C)) :
    t=4 ∨ t=13 := by
  simp only [Terminal56SixSixteenSixteenSeventh.OuterEleven,
    Terminal56SixSixteenSixteenSeventh.OuterSixteen,
    Terminal56SixSixteenSixteenSeventh.Middle] at selected
  omega

theorem high_digit_lower (t B : Nat) (hB : B≤1) (ht : t=4 ∨ t=13) :
    3≤(t+B)%10 := by
  rcases ht with ht | ht <;> omega

theorem coordinate55 (r a : Nat) :
    ((step 55 [7,6,3,5,8,8,7,r] a).take 8).getD 7 0 =
      r%10+(r+a)%10 := by
  rfl

theorem coordinate56 (w b : Nat) :
    ((step 56 [14,12,6,10,16,16,14,w] b).take 7).getD 6 0 =
      (w+1)%10+(14+(w+b)/10)%10 := by
  rfl

theorem coordinate57 (k A : Nat) :
    ((step 57 [8,9,7,8,14,12,k] A).take 7).getD 6 0 =
      (k+1)%10+(k+A)%10 := by
  rfl

theorem coordinate58 (u B : Nat) :
    ((step 58 [16,18,14,17,9,5,u] B).take 7).getD 6 0 =
      u%10+(5+(u+B)/10)%10 := by
  rfl

theorem coordinate59 (v C : Nat) :
    ((step 59 [15,16,14,13,7,15,v] C).take 7).getD 6 0 =
      (v+1)%10+(v+C)%10 := by
  rfl

theorem coordinate60 (z D : Nat) :
    ((step 60 [11,14,10,7,16,10,z] D).take 6).getD 5 0 =
      (z+1)%10+(10+(z+D)/10)%10 := by
  rfl

def Port (r a w b d k A u f v C z D h R : Nat) : Prop :=
  (r=4 ∧ a=1 ∧ w=9 ∧ b=0 ∧ d=0 ∧ k=4 ∧ A=1 ∧ u=10 ∧ f=1 ∧
    v=6 ∧ z=13+C ∧ h=1 ∧ R=5+C) ∨
  (r=4 ∧ a=1 ∧ w=9 ∧ b=1 ∧ d=1 ∧ k=5 ∧ A=0 ∧ u=11 ∧ f=1 ∧
    v=7 ∧ z=15+C ∧ h=1 ∧ R=7+C) ∨
  (r=5 ∧ a=0 ∧ w=10 ∧ d=1 ∧ k=6 ∧ A=0 ∧ u=13 ∧ f=1 ∧
    v=9 ∧ C=0 ∧ z=9 ∧ D=1 ∧ h=1 ∧ R=1)

theorem eighth_ports
    (r w k u v z R : Nat) (a b A B C D d f h : Fin 2)
    (rLower : 3≤r) (rUpper : r≤18)
    (gate55 : (r+a.val)/10=0)
    (image55 : w=r%10+(r+a.val)%10)
    (link56 : d.val=(w+b.val)/10)
    (image56 : k=(w+1)%10+(14+d.val)%10)
    (gate57 : (k+A.val)/10=0)
    (image57 : u=(k+1)%10+(k+A.val)%10)
    (link58 : f.val=(u+B.val)/10)
    (image58 : v=u%10+(5+f.val)%10)
    (gate59 : (v+C.val)/10=0)
    (image59 : z=(v+1)%10+(v+C.val)%10)
    (link60 : h.val=(z+D.val)/10)
    (image60 : R=(z+1)%10+(10+h.val)%10)
    (lower61 : 1≤R) (upper61 : R≤8) :
    Port r a.val w b.val d.val k A.val u f.val v C.val z D.val h.val R := by
  have ha := a.isLt
  have hb := b.isLt
  have hA := A.isLt
  have hB := B.isLt
  have hC := C.isLt
  have hD := D.isLt
  have hd := d.isLt
  have hf := f.isLt
  have hh := h.isLt
  have ra : r+a.val≤9 := by omega
  have rm : r%10=r := Nat.mod_eq_of_lt (by omega)
  have ram : (r+a.val)%10=r+a.val := Nat.mod_eq_of_lt (by omega)
  rw [rm,ram] at image55
  have wFormula : w=2*r+a.val := by omega
  have wBounds : 6≤w ∧ w≤18 := by omega
  have dm : (14+d.val)%10=4+d.val := by omega
  rw [dm] at image56
  have kBounds : 4≤k ∧ k≤9 := by omega
  have kam : (k+A.val)%10=k+A.val := Nat.mod_eq_of_lt (by omega)
  rw [kam] at image57
  have fm : (5+f.val)%10=5+f.val := Nat.mod_eq_of_lt (by omega)
  rw [fm] at image58
  have vcm : (v+C.val)%10=v+C.val := Nat.mod_eq_of_lt (by omega)
  rw [vcm] at image59
  have hm : (10+h.val)%10=h.val := by omega
  rw [hm] at image60
  have kNotNine : k≠9 := by
    intro k9
    have A0 : A.val=0 := by omega
    have u9 : u=9 := by simpa only [k9,A0] using image57
    have um : u%10=9 := by rw [u9]
    rw [um] at image58
    omega
  have kUpper : k≤8 := by omega
  have km : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
  rw [km] at image57
  have uFormula : u=2*k+1+A.val := by omega
  have uBounds : 9≤u ∧ u≤18 := by omega
  have uLower : 10≤u := by
    by_cases small : u<10
    · have um := Nat.mod_eq_of_lt small
      rw [um] at image58
      omega
    · omega
  have f1 : f.val=1 := by omega
  have um : u%10=u-10 := by omega
  rw [um,f1] at image58
  have vFormula : v=u-4 := by omega
  have uUpper : u≤13 := by omega
  have kChoice : k=4 ∨ k=5 ∨ k=6 := by omega
  rcases kChoice with k4 | k5 | k6
  · have A1 : A.val=1 := by omega
    have u10 : u=10 := by omega
    have v6 : v=6 := by omega
    have d0 : d.val=0 := by omega
    have w9 : w=9 := by omega
    have b0 : b.val=0 := by omega
    have r4 : r=4 := by omega
    have a1 : a.val=1 := by omega
    have vm : (v+1)%10=7 := by rw [v6]
    rw [vm] at image59
    have z13 : z=13+C.val := by omega
    have h1 : h.val=1 := by omega
    have R5 : R=5+C.val := by omega
    exact Or.inl ⟨r4,a1,w9,b0,d0,k4,A1,u10,f1,v6,z13,h1,R5⟩
  · have w9 : w=9 := by omega
    have d1 : d.val=1 := by omega
    have b1 : b.val=1 := by omega
    have r4 : r=4 := by omega
    have a1 : a.val=1 := by omega
    have u11 : u=11+A.val := by omega
    have v7 : v=7+A.val := by omega
    have vm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rw [vm] at image59
    have z15 : z=15+2*A.val+C.val := by omega
    have h1 : h.val=1 := by omega
    have A0 : A.val=0 := by omega
    have u11' : u=11 := by omega
    have v7' : v=7 := by omega
    have z15' : z=15+C.val := by omega
    have R7 : R=7+C.val := by omega
    exact Or.inr (Or.inl ⟨r4,a1,w9,b1,d1,k5,A0,u11',f1,v7',z15',h1,R7⟩)
  · have A0 : A.val=0 := by omega
    have u13 : u=13 := by omega
    have v9 : v=9 := by omega
    have C0 : C.val=0 := by omega
    have w10 : w=10 := by omega
    have d1 : d.val=1 := by omega
    have r5 : r=5 := by omega
    have a0 : a.val=0 := by omega
    have z9 : z=9 := by simpa only [v9,C0] using image59
    have R1 : R=1 := by omega
    have h1 : h.val=1 := by omega
    have D1 : D.val=1 := by omega
    exact Or.inr (Or.inr ⟨r5,a0,w10,d1,k6,A0,u13,f1,v9,C0,z9,D1,h1,R1⟩)

theorem port_values (r a w b d k A u f v C z D h R : Nat) (hC : C≤1)
    (selected : Port r a w b d k A u f v C z D h R) :
    (r=4 ∨ r=5) ∧ f=1 ∧ h=1 ∧ (R=1 ∨ R=5 ∨ R=6 ∨ R=7 ∨ R=8) := by
  simp only [Port] at selected
  omega

#print axioms seventh54_values
#print axioms high_digit_lower
#print axioms coordinate55
#print axioms coordinate56
#print axioms coordinate57
#print axioms coordinate58
#print axioms coordinate59
#print axioms coordinate60
#print axioms eighth_ports
#print axioms port_values
end W20ScalarT240.Terminal56SixSixteenSixteenSevenEighth
