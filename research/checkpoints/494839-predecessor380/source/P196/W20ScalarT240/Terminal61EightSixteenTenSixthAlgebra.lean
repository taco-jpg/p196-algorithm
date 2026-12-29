import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra
import P196.W20ScalarT240.Terminal65ThirteenFourthPortsActual

namespace W20ScalarT240.Terminal61EightSixteenTenSixth
open Terminal76Boundary Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have h : a.val=0 ∨ a.val=1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem row62_ten (a : Fin 2) :
    row62 16 10 a=[15,12,17,13,1+a.val] := by
  rcases bit_cases a with rfl | rfl <;> rfl

theorem row63_ten (a b : Fin 2) :
    row63 16 10 a b=[7,9,11,12,5+a.val] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> rfl

theorem row64_ten (a b c : Fin 2) :
    row64 16 10 a b c=[15,9,3,5,11+2*a.val+c.val] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> rfl

theorem row65_ten (a b c d : Fin 2) :
    row65 16 10 a b c d=[5,13,8,7+2*a.val+c.val] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;> rfl

theorem fourth_ports (a c k : Fin 2)
    (h : Terminal65ThirteenFourthPorts.Port 8 (7+2*a.val+c.val) k.val) :
    a.val=1 ∧ ((c.val=0 ∧ k.val=1) ∨ (c.val=1 ∧ k.val=0)) := by
  have ha := a.isLt
  have hc := c.isLt
  have hk := k.isLt
  simp only [Terminal65ThirteenFourthPorts.Port,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem coordinate61 (y a : Nat) :
    ((step 61 [7,6,8,16,10,y] a).take 6).getD 5 0=
      (y+1)%10+(y+a)%10 := by
  rfl

theorem coordinate62 (t b : Nat) (ht : t≤18) (hb : b≤1) :
    ((step 62 [15,12,17,13,2,t] b).take 6).getD 5 0=
      t%10+2+(t+b)/10 := by
  change t%10+(2+(t+b)/10)%10=t%10+2+(t+b)/10
  have hq : (t+b)/10≤1 := by omega
  omega

theorem source_lower (y t z : Fin 19) (a b c : Fin 2)
    (first : (y.val+a.val)/10=1)
    (image62 : t.val=(y.val+1)%10+(y.val+a.val)%10)
    (image63 : z.val=t.val%10+2+(t.val+b.val)/10)
    (third : (z.val+c.val)/10=1) : 13≤y.val := by
  have hy := y.isLt
  have ht := t.isLt
  have hz := z.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  by_cases h : 13≤y.val
  · exact h
  · have ytwelve : y.val≤12 := by omega
    have ynine : 9≤y.val := by omega
    have tsix : t.val≤6 := by
      by_cases nine : y.val=9
      · have aOne : a.val=1 := by omega
        rw [nine,aOne] at image62
        omega
      · have remY : (y.val+1)%10=y.val+1-10 := by omega
        have remYA : (y.val+a.val)%10=y.val+a.val-10 := by omega
        rw [remY,remYA] at image62
        omega
    have remainder : t.val%10=t.val := Nat.mod_eq_of_lt (by omega)
    have quotient : (t.val+b.val)/10=0 := by omega
    rw [remainder,quotient] at image63
    have zeight : z.val≤8 := by omega
    omega

#print axioms fourth_ports
#print axioms source_lower
end W20ScalarT240.Terminal61EightSixteenTenSixth
