import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra
import P196.W20ScalarT240.Terminal65ThirteenFourthPortsActual

namespace W20ScalarT240.Terminal61EightSixteenFifteenSixth
open Terminal76Boundary Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SixthPort (y a t z c v d x : Nat) : Prop :=
  (((y=3 ∧ a=0 ∧ t=7) ∨ (y=7 ∧ a=1 ∧ t=16)) ∧
    z=9 ∧ c=1 ∧ v=9 ∧ d=0 ∧ x=4) ∨
  (((y=3 ∧ a=1 ∧ t=8) ∨ (y=8 ∧ a=0 ∧ t=17)) ∧
    z=10 ∧ c=1 ∧ v=1 ∧ x=6) ∨
  (y=8 ∧ a=1 ∧ t=18 ∧ z=11 ∧ v=2+c ∧ x=7+c)

private theorem bit_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have bound := a.isLt
  have choice : a.val=0 ∨ a.val=1 := by omega
  rcases choice with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

theorem row62_fifteen (a : Fin 2) :
    row62 16 15 a=[15,12,17,13,11+a.val] := by
  rcases bit_cases a with rfl | rfl <;> rfl

theorem row63_fifteen (a b : Fin 2) :
    row63 16 15 a b=[7,9,11,12,6+a.val] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> rfl

theorem row64_fifteen (a b c : Fin 2) :
    row64 16 15 a b c=[15,9,3,5,13+2*a.val+c.val] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> rfl

theorem row65_fifteen (a b c d : Fin 2) :
    row65 16 15 a b c d=[5,13,8,9+2*a.val+c.val] := by
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;> rfl

theorem fourth_ports (a c k : Fin 2)
    (h : Terminal65ThirteenFourthPorts.Port 8 (9+2*a.val+c.val) k.val) :
    a.val=0 ∧ ((c.val=0 ∧ k.val=1) ∨ (c.val=1 ∧ k.val=0)) := by
  have ha := a.isLt
  have hc := c.isLt
  have hk := k.isLt
  simp only [Terminal65ThirteenFourthPorts.Port,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem coordinate61 (y a : Nat) :
    ((step 61 [7,6,8,16,15,y] a).take 6).getD 5 0=
      (y+1)%10+(y+a)%10 := by rfl

theorem coordinate62 (t b : Nat) (ht : t≤18) (hb : b≤1) :
    ((step 62 [15,12,17,13,11,t] b).take 6).getD 5 0=
      (t+1)%10+1+(t+b)/10 := by
  change (t+1)%10+(11+(t+b)/10)%10=(t+1)%10+1+(t+b)/10
  have quotient : (t+b)/10≤1 := by omega
  omega

theorem coordinate63 (z c : Nat) :
    ((step 63 [7,9,11,12,6,z] c).take 6).getD 5 0=
      z%10+(z+c)%10 := by rfl

theorem coordinate64 (v d : Nat) (hv : v≤18) (hd : d≤1) :
    ((step 64 [15,9,3,5,14,v] d).take 5).getD 4 0=
      (v+1)%10+4+(v+d)/10 := by
  change (v+1)%10+(14+(v+d)/10)%10=(v+1)%10+4+(v+d)/10
  have quotient : (v+d)/10≤1 := by omega
  omega

private theorem middle_inverse (t b n : Nat)
    (ht : t≤18) (hb : b≤1) (hn : 9≤n)
    (image : n=(t+1)%10+1+(t+b)/10) :
    (t+2=n ∧ t≤8) ∨ (t=n+7 ∧ 10≤t) := by
  have quotient : (t+b)/10≤1 := by omega
  have quotientCases : (t+b)/10=0 ∨ (t+b)/10=1 := by omega
  rcases quotientCases with zero | one
  · left
    have bound : t≤9 := by omega
    have notNine : t≠9 := by
      intro nine
      rw [zero,nine] at image
      omega
    have small : t+1<10 := by omega
    rw [zero,Nat.mod_eq_of_lt small] at image
    exact ⟨by omega,by omega⟩
  · right
    have bound : 9≤t := by omega
    have notNine : t≠9 := by
      intro nine
      rw [one,nine] at image
      omega
    have large : 10≤t := by omega
    have remainder : (t+1)%10=t-9 := by omega
    rw [one,remainder] at image
    exact ⟨by omega,large⟩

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
    (image63 : z.val=(t.val+1)%10+1+(t.val+b.val)/10)
    (image64 : v.val=z.val%10+(z.val+c.val)%10)
    (image65 : x.val=(v.val+1)%10+4+(v.val+d.val)/10)
    (zero61 : (y.val+a.val)/10=0)
    (one63 : (z.val+c.val)/10=1)
    (cover65 : x.val∈[1,2,3,4,6,7,8,9]) :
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
  have quotient : (t.val+b.val)/10≤1 := by omega
  have lowerZ : 9≤z.val := by omega
  have upperZ : z.val≤11 := by omega
  have source := middle_inverse t b z (Nat.le_of_lt_succ t.isLt)
    (Nat.le_of_lt_succ b.isLt) lowerZ image63
  have zCases : z.val=9 ∨ z.val=10 ∨ z.val=11 := by omega
  rcases zCases with zNine | zTen | zEleven
  · have cOne : c.val=1 := by omega
    have vNine : v.val=9 := by
      simpa only [zNine,cOne] using image64
    have dZero : d.val=0 := by
      by_cases zero : d.val=0
      · exact zero
      · have one : d.val=1 := by omega
        rw [vNine,one] at image65
        omega
    have xFour : x.val=4 := by
      simpa only [vNine,dZero] using image65
    have tCases : t.val=7 ∨ t.val=16 := by
      rcases source with left | right <;> omega
    have linear := source_linear y t a (Nat.le_of_lt_succ y.isLt)
      (Nat.le_of_lt_succ a.isLt) zero61 image62 (by omega)
    have choices : (y.val=3 ∧ a.val=0 ∧ t.val=7) ∨
        (y.val=7 ∧ a.val=1 ∧ t.val=16) := by
      rcases tCases with seven | sixteen
      · exact Or.inl ⟨by omega,by omega,seven⟩
      · exact Or.inr ⟨by omega,by omega,sixteen⟩
    exact Or.inl ⟨choices,zNine,cOne,vNine,dZero,xFour⟩
  · have remainder : (10+c.val)%10=c.val := by omega
    have vEq : v.val=c.val := by
      have tenMod : (10 : Nat)%10=0 := rfl
      simpa only [zTen,remainder,tenMod,Nat.zero_add] using image64
    have vBound : v.val≤1 := by omega
    have vq : (v.val+d.val)/10=0 := by omega
    have vr : (v.val+1)%10=v.val+1 := Nat.mod_eq_of_lt (by omega)
    rw [vq,vr] at image65
    have cOne : c.val=1 := by omega
    have vOne : v.val=1 := by omega
    have xSix : x.val=6 := by omega
    have tCases : t.val=8 ∨ t.val=17 := by
      rcases source with left | right <;> omega
    have linear := source_linear y t a (Nat.le_of_lt_succ y.isLt)
      (Nat.le_of_lt_succ a.isLt) zero61 image62 (by omega)
    have choices : (y.val=3 ∧ a.val=1 ∧ t.val=8) ∨
        (y.val=8 ∧ a.val=0 ∧ t.val=17) := by
      rcases tCases with eight | seventeen
      · exact Or.inl ⟨by omega,by omega,eight⟩
      · exact Or.inr ⟨by omega,by omega,seventeen⟩
    exact Or.inr (Or.inl ⟨choices,zTen,cOne,vOne,xSix⟩)
  · have remainder : (11+c.val)%10=1+c.val := by omega
    have vEq : v.val=2+c.val := by
      rw [zEleven,remainder] at image64
      omega
    have vBound : v.val≤3 := by omega
    have vq : (v.val+d.val)/10=0 := by omega
    have vr : (v.val+1)%10=v.val+1 := Nat.mod_eq_of_lt (by omega)
    rw [vq,vr] at image65
    have xEq : x.val=7+c.val := by omega
    have tEighteen : t.val=18 := by
      rcases source with left | right <;> omega
    have linear := source_linear y t a (Nat.le_of_lt_succ y.isLt)
      (Nat.le_of_lt_succ a.isLt) zero61 image62 (by omega)
    exact Or.inr (Or.inr ⟨by omega,by omega,tEighteen,zEleven,vEq,xEq⟩)

theorem nonfour_values (y a t z c v d x : Nat) (hc : c≤1)
    (port : SixthPort y a t z c v d x) (notFour : x≠4) :
    y∈[3,8] ∧ x∈[6,7,8] := by
  unfold SixthPort at port
  rcases port with first | second | third
  · exact False.elim (notFour first.2.2.2.2.2)
  · rcases second.1 with left | right
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      exact ⟨Or.inl left.1,Or.inl second.2.2.2.2⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      exact ⟨Or.inr right.1,Or.inl second.2.2.2.2⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨Or.inr third.1,by omega⟩

theorem four_source (y a t z c v d x : Nat) (hc : c≤1)
    (port : SixthPort y a t z c v d x) (four : x=4) :
    v=9 ∧ d=0 := by
  unfold SixthPort at port
  rcases port with first | second | third
  · exact ⟨first.2.2.2.1,first.2.2.2.2.1⟩
  · omega
  · omega

theorem old64_zero (y a t z c v d x : Nat) (hc : c≤1) (hd : d≤1)
    (port : SixthPort y a t z c v d x) : (v+d)/10=0 := by
  have small : v+d<10 := by
    unfold SixthPort at port
    rcases port with first | second | third <;> omega
  exact Nat.div_eq_of_lt small


theorem incoming60_sixth (p v e f : Nat)
    (hp : p≤18) (hv : v≤18) (he : e≤1) (hf : f≤1)
    (fourth : 16=p%10+(7+(p+e)/10)%10)
    (fifth : 15=(v+p/10)%10+(p+e)%10)
    (link : e=(v+f)/10) : v=6 ∨ v=15 := by
  have quotient : (p+e)/10≤1 := by omega
  have outer : (7+(p+e)/10)%10=7+(p+e)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [outer] at fourth
  have quotientCases : (p+e)/10=0 ∨ (p+e)/10=1 := by omega
  have pCases : (p=9 ∧ e=0) ∨ p=18 := by
    rcases quotientCases with zero | one
    · left
      have small : p<10 := by omega
      rw [zero,Nat.mod_eq_of_lt small] at fourth
      exact ⟨by omega,by omega⟩
    · right
      rw [one] at fourth
      by_cases small : p<10
      · rw [Nat.mod_eq_of_lt small] at fourth
        omega
      · have remainder : p%10=p-10 := by omega
        rw [remainder] at fourth
        omega
  rcases pCases with ⟨pNine,eZero⟩ | pEighteen
  · left
    have small : v<10 := by omega
    rw [pNine,eZero] at fifth
    change 15=v%10+9 at fifth
    rw [Nat.mod_eq_of_lt small] at fifth
    omega
  · have eCases : e=0 ∨ e=1 := by omega
    rcases eCases with eZero | eOne
    · left
      have bound : v≤9 := by omega
      rw [pEighteen,eZero] at fifth
      have notNine : v≠9 := by
        intro nine
        rw [nine] at fifth
        omega
      have remainder : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
      change 15=(v+1)%10+8 at fifth
      rw [remainder] at fifth
      omega
    · right
      have bound : 9≤v := by omega
      rw [pEighteen,eOne] at fifth
      have notNine : v≠9 := by
        intro nine
        rw [nine] at fifth
        omega
      have remainder : (v+1)%10=v-9 := by omega
      change 15=(v+1)%10+9 at fifth
      rw [remainder] at fifth
      omega

#print axioms fourth_ports
#print axioms sixth_joint
#print axioms nonfour_values
#print axioms incoming60_sixth
end W20ScalarT240.Terminal61EightSixteenFifteenSixth
