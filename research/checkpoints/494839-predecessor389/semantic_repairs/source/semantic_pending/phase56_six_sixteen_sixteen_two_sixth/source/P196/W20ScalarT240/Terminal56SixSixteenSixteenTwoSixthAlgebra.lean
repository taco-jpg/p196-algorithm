import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem sixth62_image (u a : Nat) :
    ((step 61 [7,6,8,14,8,u] a).take 6).getD 5 0=
      u%10+(u+a)%10 := by rfl

theorem sixth63_image (p b : Nat) :
    ((step 62 [15,12,17,8,17,p] b).take 6).getD 5 0=
      (p+1)%10+(17+(p+b)/10)%10 := by rfl

theorem sixth64_image (v c : Nat) :
    ((step 63 [7,9,11,16,16,v] c).take 6).getD 5 0=
      (v+1)%10+(v+c)%10 := by rfl

theorem sixth61_bounds (u a p b v c w d z : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (cut61 : (u+a)/10=0)
    (image62 : p=u%10+(u+a)%10)
    (image63 : v=(p+1)%10+(17+(p+b)/10)%10)
    (cut63 : (v+c)/10=1)
    (image64 : w=(v+1)%10+(v+c)%10)
    (future : z=(w+1)%10+4+(w+d)/10)
    (upper : z≤9) (not_five : z≠5) : 1≤u ∧ u≤8 := by
  have bound : u≤9 := by omega
  have not_zero : u≠0 := by
    intro zero
    have remA : a%10=a := Nat.mod_eq_of_lt (by omega)
    have pa : p=a := by
      simpa only [zero,Nat.zero_add,remA,(show 0%10=0 from rfl)] using image62
    have quotient : (a+b)/10=0 := by omega
    have digit : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    have va : v=a+8 := by
      rw [pa,quotient,digit] at image63
      omega
    have aone : a=1 := by rw [va] at cut63; omega
    have vnine : v=9 := by omega
    have cone : c=1 := by rw [vnine] at cut63; omega
    have wzero : w=0 := by
      rw [vnine,cone] at image64
      exact image64
    have quotientD : d/10=0 := by omega
    simp only [wzero,Nat.zero_add,quotientD,(show 1%10=1 from rfl)] at future
    exact not_five (by omega)
  have not_nine : u≠9 := by
    intro nine
    have azero : a=0 := by rw [nine] at cut61; omega
    have peighteen : p=18 := by
      rw [nine,azero] at image62
      exact image62
    have quotient : (18+b)/10=1 := by omega
    have vseventeen : v=17 := by
      rw [peighteen,quotient] at image63
      exact image63
    have digit : (17+c)%10=7+c := by omega
    have wc : w=15+c := by
      rw [vseventeen,digit] at image64
      omega
    have lastQuotient : (w+d)/10=1 := by omega
    have lastDigit : (w+1)%10=6+c := by omega
    rw [lastQuotient,lastDigit] at future
    omega
  exact ⟨by omega,by omega⟩

theorem seventh60_image (n e : Nat) :
    ((step 59 [15,16,14,13,7,15,n] e).take 7).getD 6 0=
      (n+1)%10+(n+e)%10 := by rfl

theorem sixth61_image (s f : Nat) :
    ((step 60 [11,14,10,7,16,10,s] f).take 6).getD 5 0=
      (s+1)%10+(10+(s+f)/10)%10 := by rfl

def TailPorts (a c e f u : Nat) : Prop :=
  c=0 ∧ ((a=0 ∧ u=7+e) ∨ (a=1 ∧ e=0 ∧ f=1 ∧ u=1))

theorem tail_ports (a b c d e f t l m n s u : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hd : d≤1) (he : e≤1) (hf : f≤1)
    (image56 : t=10%10+(10+a)%10)
    (image57 : l=t%10+5+(t+b)/10)
    (image58 : m=(l+1)%10+(l+c)%10)
    (image59 : n=m%10+5+(m+d)/10)
    (cut59 : (n+e)/10=0)
    (image60 : s=(n+1)%10+(n+e)%10)
    (image61 : u=(s+1)%10+(10+(s+f)/10)%10)
    (lower : 1≤u) (upper : u≤8) : TailPorts a c e f u := by
  have remA : (10+a)%10=a := by omega
  have ta : t=a := by
    rw [remA] at image56
    simpa only [(show 10%10=0 from rfl),Nat.zero_add] using image56
  have quotient56 : (t+b)/10=0 := by omega
  have digit56 : t%10=t := Nat.mod_eq_of_lt (by omega)
  have la : l=5+a := by
    rw [quotient56,digit56] at image57
    omega
  have low58 : (l+1)%10=l+1 := Nat.mod_eq_of_lt (by omega)
  have high58 : (l+c)%10=l+c := Nat.mod_eq_of_lt (by omega)
  have mac : m=11+2*a+c := by
    rw [low58,high58] at image58
    omega
  have quotient58 : (m+d)/10=1 := by omega
  have digit58 : m%10=1+2*a+c := by omega
  have nac : n=7+2*a+c := by
    rw [quotient58,digit58] at image59
    omega
  have gate : 2*a+c+e≤2 := by rw [nac] at cut59; omega
  have cases : a=0 ∨ a=1 := by omega
  rcases cases with azero | aone
  · have low60 : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
    have high60 : (n+e)%10=n+e := Nat.mod_eq_of_lt (by omega)
    have sc : s=15+2*c+e := by
      rw [low60,high60] at image60
      omega
    have quotient60 : (s+f)/10=1 := by omega
    have digit60 : (s+1)%10=s-9 := by omega
    have uc : u=7+2*c+e := by
      rw [quotient60,digit60] at image61
      omega
    have czero : c=0 := by omega
    exact ⟨czero,Or.inl ⟨azero,by omega⟩⟩
  · have czero : c=0 := by omega
    have ezero : e=0 := by omega
    have nnine : n=9 := by omega
    have snine : s=9 := by
      rw [nnine,ezero] at image60
      exact image60
    have quotient60 : (s+f)/10=f := by omega
    have uf : u=f := by
      rw [snine] at quotient60 image61
      rw [quotient60] at image61
      have digit : (10+f)%10=f := by omega
      rw [digit] at image61
      simpa only [(show (9+1)%10=0 from rfl),Nat.zero_add] using image61
    have fone : f=1 := by omega
    exact ⟨czero,Or.inr ⟨aone,ezero,fone,by omega⟩⟩

theorem tail_values (a c e f u : Nat) (he : e≤1)
    (picked : TailPorts a c e f u) : c=0 ∧ u∈[1,7,8] := by
  refine ⟨picked.1,?_⟩
  rcases picked.2 with ⟨_,hu⟩ | ⟨_,_,_,hu⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

#print axioms sixth62_image
#print axioms sixth63_image
#print axioms sixth64_image
#print axioms sixth61_bounds
#print axioms seventh60_image
#print axioms sixth61_image
#print axioms tail_ports
#print axioms tail_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth
