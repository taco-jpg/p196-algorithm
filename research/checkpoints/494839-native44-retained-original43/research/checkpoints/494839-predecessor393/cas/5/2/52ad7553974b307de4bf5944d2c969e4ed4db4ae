import P196.W20ScalarT240.Terminal61EightSixteenSixteenHighClosedAlgebra

namespace W20ScalarT240.Terminal61EightSixteenSixteenLow
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have bound := a.isLt
  have choice : a.val=0 ∨ a.val=1 := by omega
  rcases choice with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

theorem row62_sixteen_zero :
    Terminal61EightHighFifth.row62 16 16 0=[15,12,17,13,13] := by rfl

theorem row63_sixteen_zero (b : Fin 2) :
    Terminal61EightHighFifth.row63 16 16 0 b=[7,9,11,12,8] := by
  rcases bit_cases b with rfl | rfl <;> rfl

theorem row64_sixteen_zero (b c : Fin 2) :
    Terminal61EightHighFifth.row64 16 16 0 b c=[15,9,3,5,17+c.val] := by
  rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> rfl

theorem row65_sixteen_zero (b c d : Fin 2) :
    Terminal61EightHighFifth.row65 16 16 0 b c d=[5,13,8,13+c.val] := by
  rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;> rfl

theorem fourth_ports (c k : Fin 2)
    (port : Terminal65ThirteenFourthPorts.Port 8 (13+c.val) k.val) :
    c.val=1 ∧ k.val=1 := by
  have cb := c.isLt
  have kb := k.isLt
  simp only [Terminal65ThirteenFourthPorts.Port,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at port
  omega

theorem coordinate61 (y a : Nat) :
    ((step 61 [7,6,8,16,16,y] a).take 6).getD 5 0=
      (y+1)%10+(y+a)%10 := by rfl

theorem coordinate62 (t b : Nat) (ht : t≤18) (hb : b≤1) :
    ((step 62 [15,12,17,13,13,t] b).take 6).getD 5 0=
      (t+1)%10+3+(t+b)/10 := by
  change (t+1)%10+(13+(t+b)/10)%10=(t+1)%10+3+(t+b)/10
  have quotient : (t+b)/10≤1 := by omega
  omega

theorem coordinate63 (z c : Nat) :
    ((step 63 [7,9,11,12,8,z] c).take 6).getD 5 0=
      z%10+(z+c)%10 := by rfl

theorem coordinate64 (v d : Nat) (hv : v≤18) (hd : d≤1) :
    ((step 64 [15,9,3,5,18,v] d).take 5).getD 4 0=
      (v+1)%10+8+(v+d)/10 := by
  change (v+1)%10+(18+(v+d)/10)%10=(v+1)%10+8+(v+d)/10
  have quotient : (v+d)/10≤1 := by omega
  omega

theorem sixth_joint (y t z v x : Fin 19) (a b c d : Fin 2)
    (image62 : t.val=(y.val+1)%10+(y.val+a.val)%10)
    (image63 : z.val=(t.val+1)%10+3+(t.val+b.val)/10)
    (image64 : v.val=z.val%10+(z.val+c.val)%10)
    (image65 : x.val=(v.val+1)%10+8+(v.val+d.val)/10)
    (zero61 : (y.val+a.val)/10=0)
    (one63 : (z.val+c.val)/10=1)
    (cover65 : x.val∈[16,17,18]) :
    y.val=8 ∧ a.val=1 ∧ t.val=18 ∧ z.val=13 ∧ c.val=1 ∧
      v.val=7 ∧ x.val=16 := by
  have hy := y.isLt
  have ht := t.isLt
  have hz := z.isLt
  have hv := v.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover65
  have tq : (t.val+b.val)/10≤1 := by omega
  have lowerZ : 9≤z.val := by omega
  have upperZ : z.val≤13 := by omega
  have notNine : z.val≠9 := by
    intro nine
    have cOne : c.val=1 := by omega
    have vNine : v.val=9 := by
      simpa only [nine,cOne] using image64
    have dq : (v.val+d.val)/10≤1 := by omega
    rw [vNine] at image65
    omega
  have zTen : 10≤z.val := by omega
  have remZ : z.val%10=z.val-10 := by omega
  have remZC : (z.val+c.val)%10=z.val+c.val-10 := by omega
  rw [remZ,remZC] at image64
  have upperV : v.val≤7 := by omega
  have vq : (v.val+d.val)/10=0 := by omega
  have remV : (v.val+1)%10=v.val+1 := Nat.mod_eq_of_lt (by omega)
  rw [vq,remV] at image65
  have vSeven : v.val=7 := by omega
  have xSixteen : x.val=16 := by omega
  have zThirteen : z.val=13 := by omega
  have cOne : c.val=1 := by omega
  have remT : (t.val+1)%10=9 := by omega
  have tqOne : (t.val+b.val)/10=1 := by omega
  have tEighteen : t.val=18 := by omega
  have yNine : y.val≤9 := by omega
  have remYA : (y.val+a.val)%10=y.val+a.val := Nat.mod_eq_of_lt (by omega)
  rw [remYA] at image62
  have yNotNine : y.val≠9 := by
    intro nine
    rw [nine] at image62
    omega
  have remY : (y.val+1)%10=y.val+1 := Nat.mod_eq_of_lt (by omega)
  rw [remY] at image62
  exact ⟨by omega,by omega,tEighteen,zThirteen,cOne,vSeven,xSixteen⟩

#print axioms fourth_ports
#print axioms sixth_joint
end W20ScalarT240.Terminal61EightSixteenSixteenLow
