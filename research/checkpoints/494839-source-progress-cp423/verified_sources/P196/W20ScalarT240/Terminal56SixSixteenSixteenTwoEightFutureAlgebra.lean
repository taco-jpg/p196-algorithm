import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoJointAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem eight_late_source (a c e f n s : Nat)
    (picked : Terminal56SixSixteenSixteenTwoSixth.TailPorts a c e f 8)
    (hf : f≤1) (lower : 5≤n)
    (cut59 : (n+e)/10=0)
    (image60 : s=(n+1)%10+(n+e)%10)
    (image61 : 8=(s+1)%10+(10+(s+f)/10)%10) :
    s=16 ∧ e=1 := by
  rcases picked.2 with left | right
  · have eone : e=1 := by omega
    have upper : n≤8 := by rw [eone] at cut59; omega
    have digitN : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
    have source : s=2*n+2 := by rw [eone,digitN] at image60; omega
    have slow : 12≤s := by omega
    have shigh : s≤18 := by omega
    have quotient : (s+f)/10=1 := by omega
    have digitS : (s+1)%10=s-9 := by omega
    rw [quotient,digitS] at image61
    exact ⟨by omega,eone⟩
  · omega

theorem seventh61_image (p f : Nat) :
    ((step 60 [11,14,10,7,16,10,16,p] f).take 7).getD 6 0=
      (p+1)%10+(16+(p+f)/10)%10 := by rfl

theorem seventh62_image (k a : Nat) :
    ((step 61 [7,6,8,14,8,8,k] a).take 7).getD 6 0=
      k%10+(k+a)%10 := by rfl

theorem seventh63_image (u b : Nat) :
    ((step 62 [15,12,17,8,17,16,u] b).take 7).getD 6 0=
      (u+1)%10+(16+(u+b)/10)%10 := by rfl

theorem seventh64_image (v c : Nat) :
    ((step 63 [7,9,11,16,16,15,v] c).take 7).getD 6 0=
      (v+1)%10+(v+c)%10 := by rfl

theorem sixth65_image (w d : Nat) :
    ((step 64 [15,9,3,14,14,12,w] d).take 6).getD 5 0=
      (w+1)%10+(12+(w+d)/10)%10 := by rfl

theorem middle_columns (k a b u v : Nat)
    (ha : a≤1) (hb : b≤1) (lower : 6≤k)
    (first : (k+a)/10=0)
    (image62 : u=k%10+(k+a)%10)
    (image63 : v=(u+1)%10+(16+(u+b)/10)%10) :
    u=2*k+a ∧ (u+b)/10=1 ∧ v+2=u ∧ 10≤v ∧ v≤16 := by
  have upper : k+a≤9 := by omega
  have digitK : k%10=k := Nat.mod_eq_of_lt (by omega)
  have highK : (k+a)%10=k+a := Nat.mod_eq_of_lt (by omega)
  have source : u=2*k+a := by rw [digitK,highK] at image62; omega
  have ulow : 12≤u := by omega
  have uhigh : u≤18 := by omega
  have quotient : (u+b)/10=1 := by omega
  have digitU : (u+1)%10=u-9 := by omega
  have target : v+2=u := by rw [quotient,digitU] at image63; omega
  exact ⟨source,quotient,target,by omega,by omega⟩

def Port (k a c e z : Nat) : Prop :=
  k=7 ∧ ((a=0 ∧ c=1 ∧ e=1 ∧ z=9) ∨ (a=1 ∧ z=10+c))

theorem select_seventh (k a b c d e u v w z : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (lower : 6≤k) (first : (k+a)/10=0)
    (image62 : u=k%10+(k+a)%10)
    (image63 : v=(u+1)%10+(16+(u+b)/10)%10)
    (image64 : w=(v+1)%10+(v+c)%10)
    (image65 : z=(w+1)%10+(12+(w+d)/10)%10)
    (last : (z+e)/10=1) :
    Port k a c e z ∧
      (u+b)/10=1 ∧ (v+c)/10=1 ∧ (w+d)/10=0 ∧
      u=14+a ∧ v=12+a := by
  obtain ⟨source,quotientU,target,vlow,vhigh⟩ :=
    middle_columns k a b u v ha hb lower first image62 image63
  have quotientV : (v+c)/10=1 := by omega
  have digitV : (v+1)%10=v-9 := by omega
  have highV : (v+c)%10=v+c-10 := by omega
  have next : w+19=2*v+c := by rw [digitV,highV] at image64; omega
  have wlow : 1≤w := by omega
  have whigh : w≤14 := by omega
  have quotientBound : (w+d)/10≤1 := by omega
  have delayed : (12+(w+d)/10)%10=2+(w+d)/10 := by omega
  have upperW : w≤8 := by
    by_cases small : w≤8
    · exact small
    · by_cases nine : w=9
      · rw [delayed,nine] at image65
        simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] at image65
        omega
      · have high : 10≤w := by omega
        have quotient : (w+d)/10=1 := by omega
        have digitW : (w+1)%10=w-9 := by omega
        rw [delayed,quotient,digitW] at image65
        omega
  have quotientW : (w+d)/10=0 := by omega
  have digitW : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
  have zvalue : z=w+3 := by rw [delayed,quotientW,digitW] at image65; omega
  have lowerW : 6≤w := by omega
  have kseven : k=7 := by omega
  have port : Port k a c e z := by
    refine ⟨kseven,?_⟩
    have bits : a=0 ∨ a=1 := by omega
    rcases bits with zero | one
    · exact Or.inl ⟨zero,by omega,by omega,by omega⟩
    · exact Or.inr ⟨one,by omega⟩
  exact ⟨port,quotientU,quotientV,quotientW,by omega,by omega⟩

#print axioms eight_late_source
#print axioms seventh61_image
#print axioms seventh62_image
#print axioms seventh63_image
#print axioms seventh64_image
#print axioms sixth65_image
#print axioms middle_columns
#print axioms select_seventh
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFuture
