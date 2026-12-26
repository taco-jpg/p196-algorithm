import P196.UniformSixRelaxationProbe.Query22SixthDepthRigidity

/-! Universal seventh/eighth-depth necessary conditions on the SAME24 arrays.
The actual bit L(6,7) remains free. No low8 or depth9 law, periodic seam,
selected hidden model, or physical realization is assumed. -/
namespace UniformSixRelaxationProbe.Query22SeventhEighthProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
open Query22TwoLapTwentyFourRules Query22FifthDepthProfile Query22SixthDepthRigidity

private theorem decimal_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eq] at split
  have remainder : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem decimal_remainder_one (n : Nat) (lo : 10≤n) (hi : n≤19) :
    n%10+10=n := by
  have quotient : n/10=1 := by omega
  have split := Nat.mod_add_div n 10
  rw [quotient] at split
  simpa only [Nat.mul_one] using split

private theorem decimal_offset_high (c b p h : Nat)
    (lo : 1≤c) (hi : c≤8) (hb : b≤1) (hp : p≤1)
    (eq : h=(c+9*b+p)/10) : h=b := by
  have bit : b=0 ∨ b=1 := by omega
  rcases bit with bit | bit
  all_goals
    rw [bit] at eq ⊢
    omega

private theorem left_sixth_scalar (p b e x : Nat)
    (hp : p≤1) (hb : b≤1) (he : e≤1) (hx : x≤18)
    (low : b=(x+e)/10)
    (step : 7=(2+9*p+b)%10+(x+p)%10) : x=5+9*b := by
  obtain ⟨lower,upper⟩ := decimal_band (x+e) b low
  clear low
  have pc : p=0 ∨ p=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases pc with p0 | p1
  · rcases bc with b0 | b1
    · have st : 7=2+x%10 := by
        simpa only [p0,b0,Nat.add_zero] using step
      clear step
      have rem : x%10=x := Nat.mod_eq_of_lt (by omega)
      rw [rem] at st
      omega
    · have st : 7=3+x%10 := by
        simpa only [p0,b1,Nat.add_zero] using step
      clear step
      have large : 10≤x := by
        by_cases edge : x=9
        · rw [edge] at st
          omega
        · omega
      have rem := decimal_remainder_one x large (by omega)
      omega
  · rcases bc with b0 | b1
    · have st : 7=1+(x+1)%10 := by
        simpa only [p1,b0] using step
      clear step
      have small : x+1<10 := by
        by_cases edge : x=9
        · rw [edge] at st
          omega
        · omega
      have rem : (x+1)%10=x+1 := Nat.mod_eq_of_lt small
      rw [rem] at st
      omega
    · have st : 7=2+(x+1)%10 := by
        simpa only [p1,b1] using step
      clear step
      have rem := decimal_remainder_one (x+1) (by omega) (by omega)
      omega

private theorem left_eighth_scalar (b p e x f : Nat)
    (hb : b≤1) (_hp : p≤1) (he : e≤1) (hx : x≤18) (hf : f≤1)
    (low : e=(x+f)/10)
    (step : 12+4*p=(2+9*b+e)%10+(x+b)%10) :
    b=0 ∧ p=0 ∧ e=1 ∧ x=9 ∧ f=1 := by
  obtain ⟨lower,upper⟩ := decimal_band (x+f) e low
  clear low
  have bc : b=0 ∨ b=1 := by omega
  rcases bc with b0 | b1
  · have first : (2+e)%10=2+e := Nat.mod_eq_of_lt (by omega)
    have st : 12+4*p=2+e+x%10 := by
      simpa only [b0,Nat.add_zero,first] using step
    clear step
    have rem_bound : x%10<10 := Nat.mod_lt x (by decide)
    have p0 : p=0 := by omega
    have e1 : e=1 := by omega
    have rem : x%10=9 := by omega
    have x9 : x=9 := by omega
    exact ⟨b0,p0,e1,x9,by omega⟩
  · have st : 12+4*p=(11+e)%10+(x+1)%10 := by
      simpa only [b1] using step
    clear step
    have first := decimal_remainder_one (11+e) (by omega) (by omega)
    have rem_bound : (x+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem middle_eighth_scalar (t y f z b e : Nat)
    (ht : t=4 ∨ t=9) (_hy : y≤18) (hf : f≤1) (hz : z≤18)
    (hb : b≤1) (he : e≤1) (small : y+f≤9)
    (low : b=(z+e)/10)
    (even : t=4+b+z%10)
    (odd : z=(y+f)%10+(y+1)%10) :
    t=9 ∧ y=2+4*b ∧ f=b ∧ z=5+9*b := by
  have rem_sum : (y+f)%10=y+f := Nat.mod_eq_of_lt (by omega)
  rw [rem_sum] at odd
  have not_edge : y≠9 := by
    intro edge
    have f0 : f=0 := by omega
    have z9 : z=9 := by simpa only [edge,f0] using odd
    rw [z9] at even
    rcases ht with ht | ht <;> omega
  have rem_next : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
  rw [rem_next] at odd
  obtain ⟨lower,upper⟩ := decimal_band (z+e) b low
  clear low
  have bc : b=0 ∨ b=1 := by omega
  rcases bc with b0 | b1
  · have rem_z : z%10=z := Nat.mod_eq_of_lt (by omega)
    rw [rem_z] at even
    rcases ht with t4 | t9
    · omega
    · refine ⟨t9,?_,?_,?_⟩ <;> omega
  · rcases ht with t4 | t9
    · omega
    · have rem_z : z%10=4 := by omega
      have z14 : z=14 := by omega
      refine ⟨t9,?_,?_,?_⟩ <;> omega

private theorem right_seventh_anchor
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a8 : a 8 6=1) (l8 : l 8 6=1) (a9 : a 9 6=11) :
    a 8 7=9 ∧ l 8 7=1 := by
  have b5 := (r.bounds 8 (by decide) 5).2.2
  have b7 := r.bounds 8 (by decide) 7
  have hh : h 8 6=(a 8 6+h 8 5)/10 := r.high 8 (by decide) 6 (by decide) (by decide)
  have q : l 8 6=(a 8 7+l 8 7)/10 := r.low 8 (by decide) 6 (by decide) (by decide)
  have t : a 9 6=(a 8 6+l 8 6)%10+(a 8 7+h 8 6)%10 := r.even 8 (by decide) (by decide) 6 (by decide) (by decide)
  constructor <;> omega

private theorem seventh_bridge
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a7 : a 7 6=10) (l7 : l 7 6=0) (a8 : a 8 7=9) :
    (a 7 7=4 ∨ a 7 7=9) ∧ l 7 7=0 := by
  have b5 := (r.bounds 7 (by decide) 5).2.2
  have b7 := r.bounds 7 (by decide) 7
  have hh : h 7 6=(a 7 6+h 7 5)/10 := r.high 7 (by decide) 6 (by decide) (by decide)
  have q : l 7 6=(a 7 7+l 7 7)/10 := r.low 7 (by decide) 6 (by decide) (by decide)
  have t : a 8 7=(a 7 7+l 7 7)%10+(a 7 7+h 7 6)%10 := r.odd 7 (by decide) (by decide) 7 (by decide) (by decide)
  constructor <;> omega

private theorem middle_seventh
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a5 : a 5 6=7) (l5 : l 5 6=1)
    (a6 : a 6 6=15) (a7 : a 7 6=10) :
    a 6 7=4+9*l 6 6 ∧ a 5 7=12+4*l 6 6 ∧ l 5 7=l 6 6 := by
  have b55 := (r.bounds 5 (by decide) 5).2.2
  have b57 := r.bounds 5 (by decide) 7
  have b65 := (r.bounds 6 (by decide) 5).2.2
  have b66 := (r.bounds 6 (by decide) 6).2.1
  have b67 := r.bounds 6 (by decide) 7
  have h5 : h 5 6=(a 5 6+h 5 5)/10 := r.high 5 (by decide) 6 (by decide) (by decide)
  have h6 : h 6 6=(a 6 6+h 6 5)/10 := r.high 6 (by decide) 6 (by decide) (by decide)
  have q5 : l 5 6=(a 5 7+l 5 7)/10 := r.low 5 (by decide) 6 (by decide) (by decide)
  have q6 : l 6 6=(a 6 7+l 6 7)/10 := r.low 6 (by decide) 6 (by decide) (by decide)
  have t6 : a 7 6=(a 6 6+l 6 6)%10+(a 6 7+h 6 6)%10 := r.even 6 (by decide) (by decide) 6 (by decide) (by decide)
  have t5 : a 6 7=(a 5 7+l 5 7)%10+(a 5 7+h 5 6)%10 := r.odd 5 (by decide) (by decide) 7 (by decide) (by decide)
  have bit : l 6 6=0 ∨ l 6 6=1 := by omega
  rcases bit with bit | bit
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem left_sixth
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a4 : a 4 5=2+9*l 4 4) (a5 : a 5 5=7) :
    a 4 6=5+9*l 4 5 ∧ h 4 6=l 4 5 := by
  have b4 := r.bounds 4 (by decide) 4
  have b5 := r.bounds 4 (by decide) 5
  have b6 := r.bounds 4 (by decide) 6
  have h5 : h 4 5=(a 4 5+h 4 4)/10 := r.high 4 (by decide) 5 (by decide) (by decide)
  have h6 : h 4 6=(a 4 6+h 4 5)/10 := r.high 4 (by decide) 6 (by decide) (by decide)
  have q5 : l 4 5=(a 4 6+l 4 6)/10 := r.low 4 (by decide) 5 (by decide) (by decide)
  have t5 : a 5 5=(a 4 5+l 4 5)%10+(a 4 6+h 4 5)%10 := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
  have hh5 : h 4 5=l 4 4 :=
    decimal_offset_high 2 (l 4 4) (h 4 4) (h 4 5)
      (by decide) (by decide) b4.2.1 b4.2.2
      (by simpa only [a4] using h5)
  have scalar_step : 7=(2+9*l 4 4+l 4 5)%10+(a 4 6+l 4 4)%10 := by
    simpa only [a4,a5,hh5] using t5
  have coefficient : a 4 6=5+9*l 4 5 :=
    left_sixth_scalar (l 4 4) (l 4 5) (l 4 6) (a 4 6)
      b4.2.1 b5.2.1 b6.2.1 b6.1 q5 scalar_step
  have carry : h 4 6=l 4 5 :=
    decimal_offset_high 5 (l 4 5) (l 4 4) (h 4 6)
      (by decide) (by decide) b5.2.1 b4.2.1
      (by simpa only [coefficient,hh5] using h6)
  exact ⟨coefficient,carry⟩

private theorem left_seventh
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a4 : a 4 6=5+9*l 4 5) (h4 : h 4 6=l 4 5)
    (a5 : a 5 6=7) :
    a 4 7=2+9*l 4 6 := by
  have b5 := (r.bounds 4 (by decide) 5).2.1
  have b6 := (r.bounds 4 (by decide) 6).2.1
  have b7 := r.bounds 4 (by decide) 7
  have q6 : l 4 6=(a 4 7+l 4 7)/10 := r.low 4 (by decide) 6 (by decide) (by decide)
  have t6 : a 5 6=(a 4 6+l 4 6)%10+(a 4 7+h 4 6)%10 := r.even 4 (by decide) (by decide) 6 (by decide) (by decide)
  have bit : l 4 5=0 ∨ l 4 5=1 := by omega
  rcases bit with bit | bit <;> omega

private theorem left_eighth_anchor
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a4 : a 4 7=2+9*l 4 6) (a5 : a 5 7=12+4*l 6 6) :
    l 4 6=0 ∧ l 6 6=0 ∧ l 4 7=1 ∧
    a 4 8=9 ∧ l 4 8=1 ∧ h 4 8=0 := by
  have b46 := r.bounds 4 (by decide) 6
  have b47 := r.bounds 4 (by decide) 7
  have b48 := r.bounds 4 (by decide) 8
  have b66 := (r.bounds 6 (by decide) 6).2.1
  have h7 : h 4 7=(a 4 7+h 4 6)/10 := r.high 4 (by decide) 7 (by decide) (by decide)
  have h8 : h 4 8=(a 4 8+h 4 7)/10 := r.high 4 (by decide) 8 (by decide) (by decide)
  have q7 : l 4 7=(a 4 8+l 4 8)/10 := r.low 4 (by decide) 7 (by decide) (by decide)
  have t7 : a 5 7=(a 4 7+l 4 7)%10+(a 4 8+h 4 7)%10 := r.even 4 (by decide) (by decide) 7 (by decide) (by decide)
  have hh7 : h 4 7=l 4 6 :=
    decimal_offset_high 2 (l 4 6) (h 4 6) (h 4 7)
      (by decide) (by decide) b46.2.1 b46.2.2
      (by simpa only [a4] using h7)
  have scalar_step :
      12+4*l 6 6=(2+9*l 4 6+l 4 7)%10+(a 4 8+l 4 6)%10 := by
    simpa only [a4,a5,hh7] using t7
  obtain ⟨l46,l66,l47,a48,l48⟩ :=
    left_eighth_scalar (l 4 6) (l 6 6) (l 4 7) (a 4 8) (l 4 8)
      b46.2.1 b66 b47.2.1 b48.1 b48.2.1 q7 scalar_step
  have hh8 : h 4 8=0 := by
    simpa only [a48,hh7,l46] using h8
  exact ⟨l46,l66,l47,a48,l48,hh8⟩

private theorem middle_eighth
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a5 : a 5 7=12) (l5 : l 5 7=0)
    (a6 : a 6 7=4) (a7 : a 7 7=4 ∨ a 7 7=9) :
    a 7 7=9 ∧
    a 5 8=2+4*l 6 7 ∧ l 5 8=l 6 7 ∧ h 5 8=0 ∧
    a 6 8=5+9*l 6 7 ∧ h 6 8=l 6 7 := by
  have b56 := (r.bounds 5 (by decide) 6).2.2
  have b58 := r.bounds 5 (by decide) 8
  have b66 := (r.bounds 6 (by decide) 6).2.2
  have b67 := (r.bounds 6 (by decide) 7).2.1
  have b68 := r.bounds 6 (by decide) 8
  have h57 : h 5 7=(a 5 7+h 5 6)/10 := r.high 5 (by decide) 7 (by decide) (by decide)
  have h58 : h 5 8=(a 5 8+h 5 7)/10 := r.high 5 (by decide) 8 (by decide) (by decide)
  have h67 : h 6 7=(a 6 7+h 6 6)/10 := r.high 6 (by decide) 7 (by decide) (by decide)
  have h68 : h 6 8=(a 6 8+h 6 7)/10 := r.high 6 (by decide) 8 (by decide) (by decide)
  have q57 : l 5 7=(a 5 8+l 5 8)/10 := r.low 5 (by decide) 7 (by decide) (by decide)
  have q67 : l 6 7=(a 6 8+l 6 8)/10 := r.low 6 (by decide) 7 (by decide) (by decide)
  have t67 : a 7 7=(a 6 7+l 6 7)%10+(a 6 8+h 6 7)%10 := r.even 6 (by decide) (by decide) 7 (by decide) (by decide)
  have t58 : a 6 8=(a 5 8+l 5 8)%10+(a 5 8+h 5 7)%10 := r.odd 5 (by decide) (by decide) 8 (by decide) (by decide)
  have hh57 : h 5 7=1 :=
    decimal_offset_high 3 1 (h 5 6) (h 5 7)
      (by decide) (by decide) (by decide) b56
      (by simpa only [a5] using h57)
  have hh67 : h 6 7=0 :=
    decimal_offset_high 4 0 (h 6 6) (h 6 7)
      (by decide) (by decide) (by decide) b66
      (by simpa only [a6] using h67)
  have small : a 5 8+l 5 8≤9 :=
    (decimal_band (a 5 8+l 5 8) 0 (by simpa only [l5] using q57)).2
  have rem_first : (4+l 6 7)%10=4+l 6 7 :=
    Nat.mod_eq_of_lt (by omega)
  have scalar_even : a 7 7=4+l 6 7+(a 6 8)%10 := by
    simpa only [a6,hh67,Nat.add_zero,rem_first] using t67
  have scalar_odd : a 6 8=(a 5 8+l 5 8)%10+(a 5 8+1)%10 := by
    simpa only [hh57] using t58
  obtain ⟨a77,a58,l58,a68⟩ :=
    middle_eighth_scalar (a 7 7) (a 5 8) (l 5 8) (a 6 8) (l 6 7) (l 6 8)
      a7 b58.1 b58.2.1 b68.1 b67 b68.2.1 small q67 scalar_even scalar_odd
  have hh58 : h 5 8=0 := by
    have eq : h 5 8=(a 5 8+1)/10 := by simpa only [hh57] using h58
    exact eq.trans (Nat.div_eq_of_lt (by omega))
  have hh68 : h 6 8=l 6 7 :=
    decimal_offset_high 5 (l 6 7) 0 (h 6 8)
      (by decide) (by decide) b67 (by decide)
      (by simpa only [a68,hh67,Nat.add_zero] using h68)
  exact ⟨a77,a58,l58,hh58,a68,hh68⟩

def SeventhCoefficients (a : Nat → Nat → Nat) : Prop :=
  a 4 7=2 ∧ a 5 7=12 ∧ a 6 7=4 ∧ a 7 7=9 ∧ a 8 7=9

def SeventhInlets (l : Nat → Nat → Nat) : Prop :=
  l 4 6=0 ∧ l 6 6=0 ∧ l 4 7=1 ∧ l 5 7=0 ∧ l 7 7=0 ∧ l 8 7=1

def EighthProfile (a l h : Nat → Nat → Nat) : Prop :=
  a 4 8=9 ∧ l 4 8=1 ∧ h 4 8=0 ∧
  a 5 8=2+4*l 6 7 ∧ l 5 8=l 6 7 ∧ h 5 8=0 ∧
  a 6 8=5+9*l 6 7 ∧ h 6 8=l 6 7

theorem seventh_eighth_profile (a l h : Nat → Nat → Nat)
    (r : Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    SeventhCoefficients a ∧ SeventhInlets l ∧ EighthProfile a l h := by
  obtain ⟨ev,od⟩ := fifth_depth_profile a l h r hv hl
  rcases ev with ⟨_,_,e4,_⟩
  rcases od with ⟨_,_,o5,_⟩
  obtain ⟨bits,cs,ls,_⟩ := sixth_depth_rigidity a l h r hv hl
  rcases bits with ⟨bit6,_⟩
  rcases cs with ⟨a56,a66,a76,a86,a96,_⟩
  rcases ls with ⟨l56,l76,l86,_⟩
  have a55 : a 5 5=7 := by have := o5.1; omega
  obtain ⟨a87,l87⟩ := right_seventh_anchor a l h r a86 l86 a96
  obtain ⟨a77alt,l77⟩ := seventh_bridge a l h r a76 l76 a87
  obtain ⟨a67p,a57p,l57p⟩ := middle_seventh a l h r a56 l56 a66 a76
  obtain ⟨a46,h46⟩ := left_sixth a l h r e4 a55
  have a47p := left_seventh a l h r a46 h46 a56
  obtain ⟨l46,l66,l47,a48,l48,h48⟩ := left_eighth_anchor a l h r a47p a57p
  have a47 : a 4 7=2 := by omega
  have a57 : a 5 7=12 := by omega
  have l57 : l 5 7=0 := by omega
  have a67 : a 6 7=4 := by omega
  obtain ⟨a77,a58,l58,h58,a68,h68⟩ :=
    middle_eighth a l h r a57 l57 a67 a77alt
  exact ⟨⟨a47,a57,a67,a77,a87⟩,
    ⟨l46,l66,l47,l57,l77,l87⟩,
    ⟨a48,l48,h48,a58,l58,h58,a68,h68⟩⟩

#print axioms UniformSixRelaxationProbe.Query22SeventhEighthProfile.seventh_eighth_profile
end UniformSixRelaxationProbe.Query22SeventhEighthProfile
