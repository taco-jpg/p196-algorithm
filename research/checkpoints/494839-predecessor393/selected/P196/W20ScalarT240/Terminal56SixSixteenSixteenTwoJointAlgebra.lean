import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoJoint
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem one_tail_value (a b c d s t u z : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (image62 : s=1%10+(1+a)%10)
    (image63 : t=(s+1)%10+(17+(s+b)/10)%10)
    (image64 : u=(t+1)%10+(t+c)%10)
    (future : z=(u+1)%10+4+(u+d)/10) :
    z=6+2*a+c := by
  have digitA : (1+a)%10=1+a := Nat.mod_eq_of_lt (by omega)
  have source : s=2+a := by rw [digitA] at image62; omega
  have quotientS : (s+b)/10=0 := by omega
  have digitS : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
  have target : t=10+a := by
    rw [quotientS,digitS] at image63
    omega
  have digitT : (t+1)%10=1+a := by omega
  have highT : (t+c)%10=a+c := by omega
  have next : u=1+2*a+c := by rw [digitT,highT] at image64; omega
  have quotientU : (u+d)/10=0 := by omega
  have digitU : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
  rw [quotientU,digitU] at future
  omega

theorem large_tail_ports (r a b c d s t u z : Nat)
    (source : r=7 ∨ r=8)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (image62 : s=r%10+(r+a)%10)
    (image63 : t=(s+1)%10+(17+(s+b)/10)%10)
    (image64 : u=(t+1)%10+(t+c)%10)
    (future : z=(u+1)%10+4+(u+d)/10)
    (lower : 6≤z) (upper : z≤8) :
    (r=7 ∧ a=1 ∧ c=1 ∧ z=6) ∨
      (r=8 ∧ a=0 ∧ z=7+c) := by
  have rlow : 7≤r := by omega
  have rhigh : r≤8 := by omega
  have digitR : r%10=r := Nat.mod_eq_of_lt (by omega)
  have digitRA : (r+a)%10=r+a := Nat.mod_eq_of_lt (by omega)
  have sourceS : s=2*r+a := by rw [digitR,digitRA] at image62; omega
  have slow : 14≤s := by omega
  have shigh : s≤17 := by omega
  have quotientS : (s+b)/10=1 := by omega
  have digitS : (s+1)%10=s-9 := by omega
  have target : t+1=s := by rw [quotientS,digitS] at image63; omega
  have tlow : 13≤t := by omega
  have thigh : t≤16 := by omega
  have digitT : (t+1)%10=t-9 := by omega
  have highT : (t+c)%10=t+c-10 := by omega
  have next : u+21=4*r+2*a+c := by
    rw [digitT,highT] at image64
    omega
  have ulow : 7≤u := by omega
  have uhigh : u≤14 := by omega
  have notSmall : ¬u≤8 := by
    intro small
    have quotientU : (u+d)/10=0 := by omega
    have digitU : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    rw [quotientU,digitU] at future
    omega
  have notNine : u≠9 := by
    intro nine
    have bound : (9+d)/10≤1 := by omega
    rw [nine] at future
    change z=4+(9+d)/10 at future
    omega
  have high : 10≤u := by omega
  have quotientU : (u+d)/10=1 := by omega
  have digitU : (u+1)%10=u-9 := by omega
  have value : z+4=u := by rw [quotientU,digitU] at future; omega
  rcases source with seven | eight
  · exact Or.inl ⟨seven,by omega,by omega,by omega⟩
  · exact Or.inr ⟨eight,by omega,by omega⟩

theorem one_late_source (a c e f n s : Nat)
    (picked : Terminal56SixSixteenSixteenTwoSixth.TailPorts a c e f 1)
    (lower : 5≤n)
    (cut59 : (n+e)/10=0)
    (image60 : s=(n+1)%10+(n+e)%10)
    (image61 : 1=(s+1)%10+(10+(s+f)/10)%10) :
    s=9 ∧ f=1 := by
  rcases picked.2 with left | right
  · omega
  · obtain ⟨_aone,ezero,fone,_⟩ := right
    have upper : n≤9 := by rw [ezero] at cut59; omega
    by_cases nine : n=9
    · have source : s=9 := by simpa only [nine,ezero] using image60
      exact ⟨source,fone⟩
    · have digitN : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
      have highN : (n+e)%10=n := by
        rw [ezero,Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      have source : s=2*n+1 := by rw [digitN,highN] at image60; omega
      have quotient : (s+f)/10=1 := by omega
      have digitS : (s+1)%10=s-9 := by omega
      rw [quotient,digitS] at image61
      omega

theorem seventh61_from60 (p f : Nat) :
    ((step 60 [11,14,10,7,16,10,9,p] f).take 7).getD 6 0=
      (p+1)%10+(9+(p+f)/10)%10 := by rfl

theorem one_high_row62 :
    (step 61 [7,6,8,14,8,1,9] 1).take 7=[15,12,17,8,17,3,9] := by rfl

theorem one_high_seventh63 (b : Fin 2) :
    ((step 62 [15,12,17,8,17,3,9] b.val).take 7).getD 6 0=12+b.val := by
  have bounded := b.isLt
  have splitB : b.val=0 ∨ b.val=1 := by omega
  rcases splitB with zero | one
  · have eqb : b=(0 : Fin 2) := Fin.ext zero
    simpa only [eqb] using
      (rfl : ((step 62 [15,12,17,8,17,3,9] (0 : Fin 2).val).take 7).getD 6 0=12+(0 : Fin 2).val)
  · have eqb : b=(1 : Fin 2) := Fin.ext one
    simpa only [eqb] using
      (rfl : ((step 62 [15,12,17,8,17,3,9] (1 : Fin 2).val).take 7).getD 6 0=12+(1 : Fin 2).val)

def Joint (r a c z : Nat) : Prop :=
  (r,a,c,z)∈[(1,0,0,6),(1,0,1,7),(7,1,1,6),(8,0,0,7),(8,0,1,8)]

theorem select_joint (r a b c d s t u z : Nat)
    (source : r∈[1,7,8])
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (image62 : s=r%10+(r+a)%10)
    (image63 : t=(s+1)%10+(17+(s+b)/10)%10)
    (image64 : u=(t+1)%10+(t+c)%10)
    (future : z=(u+1)%10+4+(u+d)/10)
    (lower : 6≤z) (upper : z≤8)
    (oneLow : r=1 → a=0) : Joint r a c z := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at source
  have cbits : c=0 ∨ c=1 := by omega
  rcases source with one | large
  · have azero := oneLow one
    have source62 : s=1%10+(1+a)%10 := by simpa only [one] using image62
    have value := one_tail_value a b c d s t u z ha hb hc hd
      source62 image63 image64 future
    rcases cbits with czero | cone
    · have zsix : z=6 := by omega
      simp [Joint,one,azero,czero,zsix]
    · have zseven : z=7 := by omega
      simp [Joint,one,azero,cone,zseven]
  · have picked := large_tail_ports r a b c d s t u z large ha hb hc hd
      image62 image63 image64 future lower upper
    rcases picked with ⟨seven,aone,cone,zsix⟩ | ⟨eight,azero,value⟩
    · simp [Joint,seven,aone,cone,zsix]
    · rcases cbits with czero | cone
      · have zseven : z=7 := by omega
        simp [Joint,eight,azero,czero,zseven]
      · have zeight : z=8 := by omega
        simp [Joint,eight,azero,cone,zeight]

theorem joint_cut61 (r a c z : Nat) (picked : Joint r a c z) :
    (a=1 ↔ r=7) := by
  simp only [Joint,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at picked
  omega

#print axioms one_tail_value
#print axioms large_tail_ports
#print axioms one_late_source
#print axioms seventh61_from60
#print axioms one_high_row62
#print axioms one_high_seventh63
#print axioms select_joint
#print axioms joint_cut61
end W20ScalarT240.Terminal56SixSixteenSixteenTwoJoint
