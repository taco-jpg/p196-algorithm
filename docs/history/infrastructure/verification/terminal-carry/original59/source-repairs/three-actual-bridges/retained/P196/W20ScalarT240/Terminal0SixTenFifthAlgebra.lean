import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Early prefix173610: exact column equations and scalar carry consequences.
All incoming bits are separate; no finite graph is a premise. -/
namespace W20ScalarT240.Terminal0SixTenFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem step0_173610 (x c : Nat) (hx : x≤18) (hc : c≤1) :
    step 0 [17,3,6,10,x] c=[11,9,7,(x+1)%10+(x+c)/10] := by
  change [4+(17+(3+(6+(10+(x+c)/10)/10)/10)/10)%10,
    6+(3+(6+(10+(x+c)/10)/10)/10)%10,
    0+(6+(10+(x+c)/10)/10)%10,
    (x+1)%10+(10+(x+c)/10)%10]=
      [11,9,7,(x+1)%10+(x+c)/10]
  have q : (x+c)/10≤1 := by omega
  have h0 : 4+(17+(3+(6+(10+(x+c)/10)/10)/10)/10)%10=11 := by omega
  have h1 : 6+(3+(6+(10+(x+c)/10)/10)/10)%10=9 := by omega
  have h2 : 0+(6+(10+(x+c)/10)/10)%10=7 := by omega
  have h3 : (x+1)%10+(10+(x+c)/10)%10=(x+1)%10+(x+c)/10 := by omega
  rw [h0,h1,h2,h3]

#print axioms step0_173610

theorem step1_1197 (z c : Nat) (hz : z≤18) (hc : c≤1) :
    step 1 [11,9,7,z] c=[3,9,15+(z+c)/10,z%10+(z+c)%10] := by
  change [2+(11+(9+(7+(z+c)/10)/10)/10)%10,
    0+(9+(7+(z+c)/10)/10)%10,8+(7+(z+c)/10)%10,
    z%10+(z+c)%10]=[3,9,15+(z+c)/10,z%10+(z+c)%10]
  have q : (z+c)/10≤1 := by omega
  have h0 : 2+(11+(9+(7+(z+c)/10)/10)/10)%10=3 := by omega
  have h1 : 0+(9+(7+(z+c)/10)/10)%10=9 := by omega
  have h2 : 8+(7+(z+c)/10)%10=15+(z+c)/10 := by omega
  rw [h0,h1,h2]

#print axioms step1_1197

theorem step2_3915 (s y c : Nat) (hs : s≤1) (hy : y≤18) (hc : c≤1) :
    step 2 [3,9,15+s,y] c=
      [9,13,5+s,(y+1)%10+5+s+(y+c)/10] := by
  change [9,9+(3+(9+(15+s+(y+c)/10)/10)/10)%10,
    (15+s)%10+(9+(15+s+(y+c)/10)/10)%10,
    (y+(15+s)/10)%10+(15+s+(y+c)/10)%10]=
      [9,13,5+s,(y+1)%10+5+s+(y+c)/10]
  have q : (y+c)/10≤1 := by omega
  have low : (15+s)/10=1 := by omega
  have h1 : 9+(3+(9+(15+s+(y+c)/10)/10)/10)%10=13 := by omega
  have h2 : (15+s)%10+(9+(15+s+(y+c)/10)/10)%10=5+s := by omega
  have h3 : (y+1)%10+(15+s+(y+c)/10)%10=
      (y+1)%10+5+s+(y+c)/10 := by omega
  rw [low,h1,h2,h3]

#print axioms step2_3915

theorem step3_9135 (s r c : Nat) (hs : s≤1) (hr : r≤18) (hc : c≤1) :
    step 3 [9,13,5+s,r] c=
      [0,7,11+2*s+(r+c)/10,r%10+(r+c)%10] := by
  change [0+(9+(13+(5+s+(r+c)/10)/10)/10)%10,
    4+(13+(5+s+(r+c)/10)/10)%10,
    (5+s+1)%10+(5+s+(r+c)/10)%10,
    (r+(5+s+1)/10)%10+(r+c)%10]=
      [0,7,11+2*s+(r+c)/10,r%10+(r+c)%10]
  have q : (r+c)/10≤1 := by omega
  have low : (5+s+1)/10=0 := by omega
  have h0 : 0+(9+(13+(5+s+(r+c)/10)/10)/10)%10=0 := by omega
  have h1 : 4+(13+(5+s+(r+c)/10)/10)%10=7 := by omega
  have h2 : (5+s+1)%10+(5+s+(r+c)/10)%10=11+2*s+(r+c)/10 := by omega
  simp only [low,Nat.add_zero,h0,h1,h2]

#print axioms step3_9135

theorem step4_0711 (s g v c : Nat)
    (hs : s≤1) (hg : g≤1) (hv : v≤18) (hc : c≤1) :
    step 4 [0,7,11+2*s+g,v] c=
      [7,9+2*s+g,(v+1)%10+1+2*s+g+(v+c)/10] := by
  change [7+(0+(7+(11+2*s+g+(v+c)/10)/10)/10)%10,
    (11+2*s+g)%10+(7+(11+2*s+g+(v+c)/10)/10)%10,
    (v+(11+2*s+g)/10)%10+(11+2*s+g+(v+c)/10)%10]=
      [7,9+2*s+g,(v+1)%10+1+2*s+g+(v+c)/10]
  have q : (v+c)/10≤1 := by omega
  have low : (11+2*s+g)/10=1 := by omega
  have h0 : 7+(0+(7+(11+2*s+g+(v+c)/10)/10)/10)%10=7 := by omega
  have h1 : (11+2*s+g)%10+(7+(11+2*s+g+(v+c)/10)/10)%10=9+2*s+g := by omega
  have h2 : (v+1)%10+(11+2*s+g+(v+c)/10)%10=
      (v+1)%10+1+2*s+g+(v+c)/10 := by omega
  rw [low,h0,h1,h2]

#print axioms step4_0711

theorem phase5_pair_gate (s g : Nat) (hs : s≤1) (hg : g≤1)
    (h : 9+2*s+g=9 ∨ 9+2*s+g=10 ∨ 9+2*s+g=14) : s=0 := by
  omega

#print axioms phase5_pair_gate

theorem four_chain
    (a b c d e z s y r g v n : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (hz : z=(4+1)%10+(4+a)/10)
    (hs : s=(z+b)/10)
    (hy : y=z%10+(z+b)%10)
    (hr : r=(y+1)%10+5+s+(y+c)/10)
    (hg : g=(r+d)/10)
    (hv : v=r%10+(r+d)%10)
    (hn : n=(v+1)%10+1+2*s+g+(v+e)/10) :
    g=0 ∧ n=7+2*b+d := by
  have z5 : z=5 := by omega
  have s0 : s=0 := by omega
  have yv : y=10+b := by omega
  have yq : (y+1)/10=1 := by omega
  have yc : (y+c)/10=1 := by omega
  have rv : r=7+b := by omega
  have rq : r/10=0 := by omega
  have rd : (r+d)/10=0 := by omega
  have g0 : g=0 := by omega
  have vv : v=14+2*b+d := by omega
  have vq : (v+1)/10=1 := by omega
  have ve : (v+e)/10=1 := by omega
  exact ⟨g0,by omega⟩

#print axioms four_chain

theorem four_inlet_gate (b d n : Nat) (hb : b≤1) (hd : d≤1)
    (hn : n=7+2*b+d) (lower : 9≤n) : b=1 := by
  omega

#print axioms four_inlet_gate

theorem eight_inlet_gate (a b : Nat) (ha : a≤1) (hb : b≤1)
    (h : ((8+1)%10+(8+a)/10+b)/10=0) : b=0 := by
  have q : (8+a)/10=0 := by omega
  rw [q] at h
  omega

#print axioms eight_inlet_gate
end W20ScalarT240.Terminal0SixTenFifth
