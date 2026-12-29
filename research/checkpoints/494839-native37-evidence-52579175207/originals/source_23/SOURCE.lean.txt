import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra
import P196.W20ScalarT240.Terminal65ThirteenFourthPortsActual

namespace W20ScalarT240.Terminal61EightSixteenFourteenSixth
open Terminal76Boundary Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def middle (a b : Fin 2) : Nat := if a.val=0 then 3+b.val else 5

def last (a b c : Fin 2) : Nat := 2*middle a b+1+c.val

def FourthPort (a b c d k : Fin 2) : Prop :=
  a.val=0 ∧ b.val=1 ∧ c.val=0 ∧ d.val=0 ∧ k.val=1

def SixthPort (y a t z c v d x : Nat) : Prop :=
  (y=5 ∧ a=1 ∧ t=12 ∧ z=3 ∧ c=1 ∧ v=7 ∧ x=16) ∨
  (y=6 ∧ a=0 ∧ t=13 ∧ z=4 ∧ v=8+c ∧ x=17+c ∧ (c=1 → d=0))

private theorem bit_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have bound := a.isLt
  have choice : a.val=0 ∨ a.val=1 := by omega
  rcases choice with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

theorem row62_fourteen (a : Fin 2) :
    row62 16 14 a=[15,12,17,13,9+a.val] := by
  rcases bit_cases a with rfl | rfl <;> rfl

theorem row63_fourteen (a b : Fin 2) :
    row63 16 14 a b=[7,9,11,12,middle a b] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> rfl

theorem row64_fourteen (a b c : Fin 2) :
    row64 16 14 a b c=[15,9,3,5,last a b c] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> rfl

theorem row65_fourteen (a b c d : Fin 2) :
    row65 16 14 a b c d=[5,13,8,(last a b c)%10+5+(last a b c+d.val)/10] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;> rfl

theorem fourth_ports (a b c d k : Fin 2)
    (h : Terminal65ThirteenFourthPorts.Port 8
      ((last a b c)%10+5+(last a b c+d.val)/10) k.val) :
    FourthPort a b c d k := by
  have bound := k.isLt
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;>
    simp [last,middle,FourthPort,Terminal65ThirteenFourthPorts.Port] at h ⊢ <;> omega

theorem coordinate61 (y a : Nat) :
    ((step 61 [7,6,8,16,14,y] a).take 6).getD 5 0=
      (y+1)%10+(y+a)%10 := by rfl

theorem coordinate62 (t b : Nat) (one : (t+b)/10=1) :
    ((step 62 [15,12,17,13,9,t] b).take 6).getD 5 0=(t+1)%10 := by
  change (t+1)%10+(9+(t+b)/10)%10=(t+1)%10
  rw [one]
  rfl

theorem coordinate63 (z c : Nat) :
    ((step 63 [7,9,11,12,4,z] c).take 6).getD 5 0=
      z%10+(z+c)%10 := by rfl

theorem coordinate64 (v d : Nat) (zero : (v+d)/10=0) :
    ((step 64 [15,9,3,5,9,v] d).take 5).getD 4 0=v+9 := by
  change v%10+(9+(v+d)/10)%10=v+9
  have small : v<10 := by omega
  rw [zero,Nat.mod_eq_of_lt small]

private theorem source_linear (y t a : Nat)
    (hy : y≤18) (ha : a≤1) (zero : (y+a)/10=0)
    (image : t=(y+1)%10+(y+a)%10) (notNine : t≠9) :
    t=2*y+1+a := by
  have small : y≤9 := by omega
  have yNotNine : y≠9 := by
    intro nine
    have azero : a=0 := by omega
    rw [nine,azero] at image
    omega
  have first : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
  have second : (y+a)%10=y+a := Nat.mod_eq_of_lt (by omega)
  rw [first,second] at image
  omega

theorem sixth_joint (y t z v x : Fin 19) (a b c d : Fin 2)
    (image62 : t.val=(y.val+1)%10+(y.val+a.val)%10)
    (image63 : z.val=(t.val+1)%10)
    (image64 : v.val=z.val%10+(z.val+c.val)%10)
    (image65 : x.val=v.val+9)
    (zero61 : (y.val+a.val)/10=0)
    (one62 : (t.val+b.val)/10=1)
    (zero63 : (z.val+c.val)/10=0)
    (zero64 : (v.val+d.val)/10=0)
    (cover65 : x.val∈[16,17,18]) :
    SixthPort y a t z c v d x := by
  have hy := y.isLt
  have ht := t.isLt
  have hz := z.isLt
  have hv := v.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover65
  have vLower : 7≤v.val := by omega
  have vUpper : v.val≤9 := by omega
  have zSmall : z.val<10 := by omega
  have zcSmall : z.val+c.val<10 := by omega
  rw [Nat.mod_eq_of_lt zSmall,Nat.mod_eq_of_lt zcSmall] at image64
  have zCases : z.val=3 ∨ z.val=4 := by omega
  have tLower : 9≤t.val := by omega
  have remainder : (t.val+1)%10=t.val-9 := by omega
  rw [remainder] at image63
  have tCases : t.val=12 ∨ t.val=13 := by
    rcases zCases with three | four <;> omega
  have linear := source_linear y t a (Nat.le_of_lt_succ y.isLt)
    (Nat.le_of_lt_succ a.isLt) zero61 image62 (by omega)
  rcases zCases with three | four
  · have tTwelve : t.val=12 := by omega
    have yFive : y.val=5 := by omega
    have aOne : a.val=1 := by omega
    have cOne : c.val=1 := by omega
    have vSeven : v.val=7 := by omega
    have xSixteen : x.val=16 := by omega
    exact Or.inl ⟨yFive,aOne,tTwelve,three,cOne,vSeven,xSixteen⟩
  · have tThirteen : t.val=13 := by omega
    have ySix : y.val=6 := by omega
    have aZero : a.val=0 := by omega
    have vEq : v.val=8+c.val := by omega
    have xEq : x.val=17+c.val := by omega
    have dGate : c.val=1 → d.val=0 := by intro one; omega
    exact Or.inr ⟨ySix,aZero,tThirteen,four,vEq,xEq,dGate⟩

theorem source_values (y a t z c v d x : Nat) (hc : c≤1)
    (port : SixthPort y a t z c v d x) :
    (y=5 ∧ a=1 ∧ x=16) ∨ (y=6 ∧ a=0 ∧ x∈[17,18]) := by
  unfold SixthPort at port
  rcases port with first | second
  · exact Or.inl ⟨first.1,first.2.1,first.2.2.2.2.2.2⟩
  · right
    refine ⟨second.1,second.2.1,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

#print axioms fourth_ports
#print axioms sixth_joint
#print axioms source_values
end W20ScalarT240.Terminal61EightSixteenFourteenSixth
