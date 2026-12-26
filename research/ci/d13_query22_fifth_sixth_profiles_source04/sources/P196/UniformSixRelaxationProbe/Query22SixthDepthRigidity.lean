import P196.UniformSixRelaxationProbe.Query22FifthDepthProfile

/-! Universal sixth-depth rigidity from the SAME two observed laps.
Actual hidden bits remain free unless a row-law argument forces them.
No selected model, periodic seam, physical realization or exclusion is assumed. -/
namespace UniformSixRelaxationProbe.Query22SixthDepthRigidity
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
open Query22TwoLapTwentyFourRules Query22FifthDepthProfile

private theorem next_sixteen_impossible
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i b c : Nat) (hi : i≤22) (he : i%2=0)
    (hb : b≤1) (hc : c≤1)
    (ha : a i 5=5+9*b) (hn : a (i+1) 5=11+5*c) :
    c=0 := by
  have bl := (r.bounds i hi 5).2.1
  have ht : a (i+1) 5=(a i 5+l i 5)%10+(a i 6+h i 5)%10 := r.even i hi he 5 (by decide) (by decide)
  have hb' : b=0 ∨ b=1 := by omega
  rcases hb' with hb' | hb' <;> omega

private theorem next_one_impossible
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i b : Nat) (hi : i≤22) (he : i%2=0)
    (hb : b≤1) (ha : a i 5=4) (hn : a (i+1) 5=1+4*b) :
    b=1 := by
  have bl := (r.bounds i hi 5).2.1
  have ht : a (i+1) 5=(a i 5+l i 5)%10+(a i 6+h i 5)%10 := r.even i hi he 5 (by decide) (by decide)
  omega

private theorem low_quotient_band (n q : Nat) (hq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  omega

private theorem small_middle_impossible
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i b : Nat) (hi : i≤18) (he : i%2=0) (hb : b≤1)
    (a0 : a i 5=2+9*b) (a1 : a (i+1) 5=2)
    (a2 : a (i+2) 5=5) (a3 : a (i+3) 5=11)
    (l1 : l (i+1) 5=1) : False := by
  have b05 := r.bounds i (by omega) 5
  have b06 := r.bounds i (by omega) 6
  have b04 := r.bounds i (by omega) 4
  have b16 := r.bounds (i+1) (by omega) 6
  have b14 := r.bounds (i+1) (by omega) 4
  have b25 := r.bounds (i+2) (by omega) 5
  have b26 := r.bounds (i+2) (by omega) 6
  have b24 := r.bounds (i+2) (by omega) 4
  have h0 : h i 5=(a i 5+h i 4)/10 := r.high i (by omega) 5 (by decide) (by decide)
  have h1 : h (i+1) 5=(a (i+1) 5+h (i+1) 4)/10 := r.high (i+1) (by omega) 5 (by decide) (by decide)
  have h2 : h (i+2) 5=(a (i+2) 5+h (i+2) 4)/10 := r.high (i+2) (by omega) 5 (by decide) (by decide)
  have q0 : l i 5=(a i 6+l i 6)/10 := r.low i (by omega) 5 (by decide) (by decide)
  have q1 : l (i+1) 5=(a (i+1) 6+l (i+1) 6)/10 := r.low (i+1) (by omega) 5 (by decide) (by decide)
  have q2 : l (i+2) 5=(a (i+2) 6+l (i+2) 6)/10 := r.low (i+2) (by omega) 5 (by decide) (by decide)
  have t05 : a (i+1) 5=(a i 5+l i 5)%10+(a i 6+h i 5)%10 := r.even i (by omega) he 5 (by decide) (by decide)
  have t06 : a (i+1) 6=(a i 6+l i 6)%10+(a i 7+h i 6)%10 := r.even i (by omega) he 6 (by decide) (by decide)
  have t25 : a (i+3) 5=(a (i+2) 5+l (i+2) 5)%10+(a (i+2) 6+h (i+2) 5)%10 := r.even (i+2) (by omega) (by omega) 5 (by decide) (by decide)
  have t16 : a (i+2) 6=(a (i+1) 6+l (i+1) 6)%10+(a (i+1) 6+h (i+1) 5)%10 := r.odd (i+1) (by omega) (by omega) 6 (by decide) (by decide)
  have high0 : h i 5=b := by
    rw [a0] at h0
    omega
  have high1 : h (i+1) 5=0 := by
    rw [a1] at h1
    omega
  have high2 : h (i+2) 5=0 := by
    rw [a2] at h2
    omega
  rw [a0, a1, high0] at t05
  rw [a2, a3, high2] at t25
  rw [high1] at t16
  rw [l1] at q1
  simp only [Nat.add_zero] at t05 t25 t16
  have low0 := low_quotient_band (a i 6+l i 6) (l i 5) q0
  have low1 := low_quotient_band (a (i+1) 6+l (i+1) 6) 1 q1
  have low2 := low_quotient_band (a (i+2) 6+l (i+2) 6) (l (i+2) 5) q2
  clear h0 h1 h2 q0 q1 q2
  have hu : a (i+1) 6≤10 := by
    have hb' : b=0 ∨ b=1 := by omega
    rcases hb' with hb' | hb' <;> omega
  omega

private theorem middle_sixth_forced
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i b : Nat) (hi : i≤18) (he : i%2=0) (hb : b≤1)
    (a0 : a i 5=2+9*b) (a1 : a (i+1) 5=7)
    (a2 : a (i+2) 5=14) (a3 : a (i+3) 5=11)
    (l1 : l (i+1) 5=0) :
    a (i+1) 6=7 ∧ l (i+1) 6=1 ∧
    a (i+2) 6=15 ∧ l (i+2) 5=1 := by
  have b05 := r.bounds i (by omega) 5
  have b06 := r.bounds i (by omega) 6
  have b04 := r.bounds i (by omega) 4
  have b16 := r.bounds (i+1) (by omega) 6
  have b14 := r.bounds (i+1) (by omega) 4
  have b25 := r.bounds (i+2) (by omega) 5
  have b26 := r.bounds (i+2) (by omega) 6
  have b24 := r.bounds (i+2) (by omega) 4
  have h0 : h i 5=(a i 5+h i 4)/10 := r.high i (by omega) 5 (by decide) (by decide)
  have h1 : h (i+1) 5=(a (i+1) 5+h (i+1) 4)/10 := r.high (i+1) (by omega) 5 (by decide) (by decide)
  have h2 : h (i+2) 5=(a (i+2) 5+h (i+2) 4)/10 := r.high (i+2) (by omega) 5 (by decide) (by decide)
  have q0 : l i 5=(a i 6+l i 6)/10 := r.low i (by omega) 5 (by decide) (by decide)
  have q1 : l (i+1) 5=(a (i+1) 6+l (i+1) 6)/10 := r.low (i+1) (by omega) 5 (by decide) (by decide)
  have q2 : l (i+2) 5=(a (i+2) 6+l (i+2) 6)/10 := r.low (i+2) (by omega) 5 (by decide) (by decide)
  have t05 : a (i+1) 5=(a i 5+l i 5)%10+(a i 6+h i 5)%10 := r.even i (by omega) he 5 (by decide) (by decide)
  have t06 : a (i+1) 6=(a i 6+l i 6)%10+(a i 7+h i 6)%10 := r.even i (by omega) he 6 (by decide) (by decide)
  have t25 : a (i+3) 5=(a (i+2) 5+l (i+2) 5)%10+(a (i+2) 6+h (i+2) 5)%10 := r.even (i+2) (by omega) (by omega) 5 (by decide) (by decide)
  have t16 : a (i+2) 6=(a (i+1) 6+l (i+1) 6)%10+(a (i+1) 6+h (i+1) 5)%10 := r.odd (i+1) (by omega) (by omega) 6 (by decide) (by decide)
  have high0 : h i 5=b := by
    rw [a0] at h0
    omega
  have high1 : h (i+1) 5=0 := by
    rw [a1] at h1
    omega
  have high2 : h (i+2) 5=1 := by
    rw [a2] at h2
    omega
  rw [a0, a1, high0] at t05
  rw [a2, a3, high2] at t25
  rw [high1] at t16
  rw [l1] at q1
  simp only [Nat.add_zero] at t05 t25 t16
  have low0 := low_quotient_band (a i 6+l i 6) (l i 5) q0
  have low1 := low_quotient_band (a (i+1) 6+l (i+1) 6) 0 q1
  have low2 := low_quotient_band (a (i+2) 6+l (i+2) 6) (l (i+2) 5) q2
  clear h0 h1 h2 q0 q1 q2
  have hlower : 4≤a (i+1) 6 := by
    have hb' : b=0 ∨ b=1 := by omega
    rcases hb' with hb' | hb' <;> omega
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem right_bridge_forced
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i : Nat) (hi : i≤18) (he : i%2=0)
    (a0 : a i 5=4) (a1 : a (i+1) 5=5)
    (a2 : a (i+2) 5=11)
    (a3 : a (i+3) 5=4 ∨ a (i+3) 5=9)
    (l1 : l (i+1) 5=1) :
    a i 6=1 ∧ l i 5=0 ∧ l i 6=1 ∧
    a (i+1) 6=11 ∧ l (i+1) 6=0 ∧
    a (i+2) 6=2 ∧ l (i+2) 5=0 ∧ a (i+3) 5=4 := by
  have b05 := r.bounds i (by omega) 5
  have b06 := r.bounds i (by omega) 6
  have b04 := r.bounds i (by omega) 4
  have b16 := r.bounds (i+1) (by omega) 6
  have b14 := r.bounds (i+1) (by omega) 4
  have b25 := r.bounds (i+2) (by omega) 5
  have b26 := r.bounds (i+2) (by omega) 6
  have b24 := r.bounds (i+2) (by omega) 4
  have h0 : h i 5=(a i 5+h i 4)/10 := r.high i (by omega) 5 (by decide) (by decide)
  have h1 : h (i+1) 5=(a (i+1) 5+h (i+1) 4)/10 := r.high (i+1) (by omega) 5 (by decide) (by decide)
  have h2 : h (i+2) 5=(a (i+2) 5+h (i+2) 4)/10 := r.high (i+2) (by omega) 5 (by decide) (by decide)
  have q0 : l i 5=(a i 6+l i 6)/10 := r.low i (by omega) 5 (by decide) (by decide)
  have q1 : l (i+1) 5=(a (i+1) 6+l (i+1) 6)/10 := r.low (i+1) (by omega) 5 (by decide) (by decide)
  have q2 : l (i+2) 5=(a (i+2) 6+l (i+2) 6)/10 := r.low (i+2) (by omega) 5 (by decide) (by decide)
  have t05 : a (i+1) 5=(a i 5+l i 5)%10+(a i 6+h i 5)%10 := r.even i (by omega) he 5 (by decide) (by decide)
  have t06 : a (i+1) 6=(a i 6+l i 6)%10+(a i 7+h i 6)%10 := r.even i (by omega) he 6 (by decide) (by decide)
  have t25 : a (i+3) 5=(a (i+2) 5+l (i+2) 5)%10+(a (i+2) 6+h (i+2) 5)%10 := r.even (i+2) (by omega) (by omega) 5 (by decide) (by decide)
  have t16 : a (i+2) 6=(a (i+1) 6+l (i+1) 6)%10+(a (i+1) 6+h (i+1) 5)%10 := r.odd (i+1) (by omega) (by omega) 6 (by decide) (by decide)
  have high0 : h i 5=0 := by
    rw [a0] at h0
    omega
  have high1 : h (i+1) 5=0 := by
    rw [a1] at h1
    omega
  have high2 : h (i+2) 5=1 := by
    rw [a2] at h2
    omega
  rw [a0, a1, high0] at t05
  rw [a2, high2] at t25
  rw [high1] at t16
  rw [l1] at q1
  simp only [Nat.add_zero] at t05 t25 t16
  have low0 := low_quotient_band (a i 6+l i 6) (l i 5) q0
  have low1 := low_quotient_band (a (i+1) 6+l (i+1) 6) 1 q1
  have low2 := low_quotient_band (a (i+2) 6+l (i+2) 6) (l (i+2) 5) q2
  clear h0 h1 h2 q0 q1 q2
  have hu : a (i+1) 6≤11 := by omega
  rcases a3 with a3 | a3
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · exfalso
    omega

private theorem odd_from_one
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (i : Nat) (hi : i≤21) (ho : i%2=1)
    (ha : a i 5=11) (hl : l i 5=1) (hn : a (i+1) 6=1) :
    a i 6=10 ∧ l i 6=0 := by
  have b4 := r.bounds i (by omega) 4
  have b6 := r.bounds i (by omega) 6
  have hh : h i 5=(a i 5+h i 4)/10 := r.high i (by omega) 5 (by decide) (by decide)
  have q : l i 5=(a i 6+l i 6)/10 := r.low i (by omega) 5 (by decide) (by decide)
  have t : a (i+1) 6=(a i 6+l i 6)%10+(a i 6+h i 5)%10 := r.odd i hi ho 6 (by decide) (by decide)
  have high5 : h i 5=1 := by
    rw [ha] at hh
    omega
  rw [high5, hn] at t
  rw [hl] at q
  have low6 := low_quotient_band (a i 6+l i 6) 1 q
  clear hh q
  constructor <;> omega

def CarryRigidity (l : Nat → Nat → Nat) : Prop :=
  l 6 4=1 ∧ l 8 4=0 ∧ l 10 4=1 ∧ l 18 4=1 ∧ l 20 4=0

def SixthCoefficients (a : Nat → Nat → Nat) : Prop :=
  a 5 6=7 ∧ a 6 6=15 ∧ a 7 6=10 ∧ a 8 6=1 ∧
  a 9 6=11 ∧ a 10 6=2 ∧ a 17 6=7 ∧ a 18 6=15

def SixthInlets (l : Nat → Nat → Nat) : Prop :=
  l 5 6=1 ∧ l 7 6=0 ∧ l 8 6=1 ∧ l 9 6=0 ∧
  l 6 5=1 ∧ l 8 5=0 ∧ l 10 5=0 ∧ l 17 6=1 ∧ l 18 5=1

theorem sixth_depth_rigidity (a l h : Nat → Nat → Nat)
    (r : Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    CarryRigidity l ∧ SixthCoefficients a ∧ SixthInlets l ∧ a 11 5=4 := by
  obtain ⟨ev,od⟩ := fifth_depth_profile a l h r hv hl
  rcases ev with ⟨_,_,e4,e6,e8,e10,_,_,e16,e18,e20⟩
  rcases od with ⟨_,_,o5,o7,o9,o11,_,_,o17,o19⟩
  have b8 := next_sixteen_impossible a l h r 6 (l 6 4) (l 8 4)
    (by decide) (by decide)
    (r.bounds 6 (by decide) 4).2.1 (r.bounds 8 (by decide) 4).2.1 e6 o7.1
  have b20 := next_sixteen_impossible a l h r 18 (l 18 4) (l 20 4)
    (by decide) (by decide)
    (r.bounds 18 (by decide) 4).2.1 (r.bounds 20 (by decide) 4).2.1 e18 o19.1
  have a7 : a 7 5=11 := by have := o7.1; omega
  have a19 : a 19 5=11 := by have := o19.1; omega
  have b6 : l 6 4=1 := by
    have bb := (r.bounds 6 (by decide) 4).2.1
    by_contra hn
    have hz : l 6 4=0 := by omega
    exact small_middle_impossible a l h r 4 (l 4 4)
      (by decide) (by decide) (r.bounds 4 (by decide) 4).2.1
      e4 (by have := o5.1; omega) (by omega) a7
      (by have := o5.2; omega)
  have b18 : l 18 4=1 := by
    have bb := (r.bounds 18 (by decide) 4).2.1
    by_contra hn
    have hz : l 18 4=0 := by omega
    exact small_middle_impossible a l h r 16 (l 16 4)
      (by decide) (by decide) (r.bounds 16 (by decide) 4).2.1
      e16 (by have := o17.1; omega) (by omega) a19
      (by have := o17.2; omega)
  have b10 := next_one_impossible a l h r 8 (l 10 4)
    (by decide) (by decide) (r.bounds 10 (by decide) 4).2.1
    (by omega) o9.1
  have mid := middle_sixth_forced a l h r 4 (l 4 4)
    (by decide) (by decide) (r.bounds 4 (by decide) 4).2.1
    e4 (by have := o5.1; omega) (by omega) a7 (by have := o5.2; omega)
  have mid2 := middle_sixth_forced a l h r 16 (l 16 4)
    (by decide) (by decide) (r.bounds 16 (by decide) 4).2.1
    e16 (by have := o17.1; omega) (by omega) a19 (by have := o17.2; omega)
  have right := right_bridge_forced a l h r 8
    (by decide) (by decide) (by omega) (by have := o9.1; omega)
    (by omega) o11.1 (by have := o9.2; omega)
  rcases mid with ⟨a5,l5,a6,l6⟩
  rcases mid2 with ⟨a17,l17,a18,l18⟩
  rcases right with ⟨a8,l85,l86,a9,l9,a10,l10,bridge⟩
  have odd7 := odd_from_one a l h r 7 (by decide) (by decide)
    a7 (by have := o7.2; omega) a8
  exact ⟨⟨b6,b8,b10,b18,b20⟩,
    ⟨a5,a6,odd7.1,a8,a9,a10,a17,a18⟩,
    ⟨l5,odd7.2,l86,l9,l6,l85,l10,l17,l18⟩,bridge⟩

#print axioms UniformSixRelaxationProbe.Query22SixthDepthRigidity.sixth_depth_rigidity
end UniformSixRelaxationProbe.Query22SixthDepthRigidity
