import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra
import P196.W20ScalarT240.Terminal65ThirteenFourthPortsActual

namespace W20ScalarT240.Terminal61EightSixteenTwelveClosed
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

def carry63 (a c : Nat) : Nat := (9+a+c)/10

def middle64 (a c : Nat) : Nat := a+(9+a+c)%10

theorem row62_twelve (a : Fin 2) :
    Terminal61EightHighFifth.row62 16 12 a=[15,12,17,13,5+a.val] := by
  rcases bit_cases a with rfl | rfl <;> rfl

theorem row63_twelve (a b : Fin 2) :
    Terminal61EightHighFifth.row63 16 12 a b=[7,9,11,12,9+a.val] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> rfl

theorem row64_twelve (a b c : Fin 2) :
    Terminal61EightHighFifth.row64 16 12 a b c=
      [15,9,3,5+carry63 a.val c.val,middle64 a.val c.val] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> rfl

theorem row65_twelve (a b c d : Fin 2) :
    Terminal61EightHighFifth.row65 16 12 a b c d=
      [5,13,8+carry63 a.val c.val,
        (middle64 a.val c.val)%10+5+carry63 a.val c.val+(middle64 a.val c.val+d.val)/10] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;> rfl

theorem fourth_ports (a c d k : Fin 2)
    (h : Terminal65ThirteenFourthPorts.Port (8+carry63 a.val c.val)
      ((middle64 a.val c.val)%10+5+carry63 a.val c.val+(middle64 a.val c.val+d.val)/10) k.val) :
    a.val=0 ∧ c.val=0 ∧ d.val=0 ∧ k.val=1 := by
  have hd := d.isLt
  have hk := k.isLt
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl
  all_goals
    simp only [carry63,middle64,Terminal65ThirteenFourthPorts.Port,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at h
    omega

theorem coordinate62 (t b : Nat) (ht : t≤18) (hb : b≤1) :
    ((step 62 [15,12,17,13,5,t] b).take 6).getD 5 0=
      t%10+5+(t+b)/10 := by
  change t%10+(5+(t+b)/10)%10=t%10+5+(t+b)/10
  have quotient : (t+b)/10≤1 := by omega
  omega

theorem coordinate63 (z c : Nat) :
    ((step 63 [7,9,11,12,9,z] c).take 6).getD 5 0=
      (z+1)%10+(z+c)%10 := by
  rfl

theorem coordinate64 (v d : Nat) (zero : (v+d)/10=0) :
    ((step 64 [15,9,3,5,9,v] d).take 5).getD 4 0=v+9 := by
  change v%10+(9+(v+d)/10)%10=v+9
  rw [zero]
  omega

theorem sixth_joint (t z v x : Fin 19) (b c d : Fin 2)
    (image63 : z.val=t.val%10+5+(t.val+b.val)/10)
    (image64 : v.val=(z.val+1)%10+(z.val+c.val)%10)
    (image65 : x.val=v.val+9)
    (zero63 : (z.val+c.val)/10=0)
    (zero64 : (v.val+d.val)/10=0)
    (cover65 : x.val∈[16,17,18]) :
    (t.val=4 ∨ t.val=13) ∧ z.val=9 ∧ c.val=0 ∧
      v.val=9 ∧ d.val=0 ∧ x.val=18 := by
  have ht := t.isLt
  have hz := z.isLt
  have hv := v.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have zfive : 5≤z.val := by omega
  have vnine : v.val≤9 := by omega
  have znine : z.val≤9 := by omega
  have zexact : z.val=9 := by
    by_cases ne : z.val=9
    · exact ne
    · have small : z.val≤8 := by omega
      have first : (z.val+1)%10=z.val+1 := Nat.mod_eq_of_lt (by omega)
      have second : (z.val+c.val)%10=z.val+c.val := Nat.mod_eq_of_lt (by omega)
      rw [first,second] at image64
      omega
  have czero : c.val=0 := by omega
  have vexact : v.val=9 := by
    rw [zexact,czero] at image64
    exact image64
  have dzero : d.val=0 := by omega
  have texact : t.val=4 ∨ t.val=13 := by
    have quotient : (t.val+b.val)/10≤1 := by omega
    have quotientCases : (t.val+b.val)/10=0 ∨ (t.val+b.val)/10=1 := by omega
    rcases quotientCases with zero | one
    · left
      have small : t.val<10 := by omega
      rw [zero,Nat.mod_eq_of_lt small] at image63
      omega
    · right
      rw [one] at image63
      by_cases small : t.val<10
      · rw [Nat.mod_eq_of_lt small] at image63
        omega
      · have remainder : t.val%10=t.val-10 := by omega
        rw [remainder] at image63
        omega
  exact ⟨texact,zexact,czero,vexact,dzero,by omega⟩

#print axioms fourth_ports
#print axioms sixth_joint
end W20ScalarT240.Terminal61EightSixteenTwelveClosed
