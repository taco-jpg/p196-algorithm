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


/- SOURCE05: scalar residue arguments isolate the failed array-context goals. -/
private theorem prefix_two_residue
    (b u x e : Nat) (hb : b≤1) (hu : u≤1) (hx : x≤18) (he : e≤1)
    (low : 10*u≤x+e ∧ x+e≤10*u+9)
    (step : 2=(2+9*b+u)%10+(x+b)%10) :
    (x+e)%10≤1 := by
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  all_goals
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl
    all_goals omega

private theorem prefix_seven_residue
    (b u x e : Nat) (hb : b≤1) (hu : u≤1) (_hx : x≤18) (he : e≤1)
    (low : 10*u≤x+e ∧ x+e≤10*u+9)
    (step : 7=(2+9*b+u)%10+(x+b)%10) :
    4≤(x+e)%10 := by
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  all_goals
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl
    all_goals omega

private theorem sum_mod_upper
    (s t y cap : Nat) (bound : s≤cap) (step : y=s+t%10) :
    y≤cap+9 := by
  omega

private theorem sum_mod_lower
    (s t y cap : Nat) (bound : cap≤s) (step : y=s+t%10) :
    cap≤y := by
  omega

private theorem odd_one_small
    (y f z : Nat) (hy : y≤10) (hf : f≤1)
    (low : 10≤y+f ∧ y+f≤19)
    (step : z=(y+f)%10+y%10) :
    z=0 ∨ z=1 ∨ z=9 := by
  rcases (show y=9 ∨ y=10 by omega) with rfl | rfl <;> omega

private theorem five_terminal_impossible
    (z w : Nat) (hw : w≤1) (choices : z=0 ∨ z=1 ∨ z=9)
    (step : 11=(5+w)%10+z%10) : False := by
  rcases choices with rfl | rfl | rfl <;> omega

private theorem odd_zero_linear
    (y f z : Nat) (low : y+f≤9)
    (step : z=(y+f)%10+y%10) :
    z=2*y+f := by
  omega

private theorem fourteen_terminal
    (z w g : Nat) (lower : 8≤z) (hz : z≤18)
    (hw : w≤1) (hg : g≤1)
    (low : 10*w≤z+g ∧ z+g≤10*w+9)
    (step : 11=(14+w)%10+(z+1)%10) :
    z=15 ∧ w=1 := by
  rcases (show w=0 ∨ w=1 by omega) with rfl | rfl <;> omega

private theorem double_fifteen
    (y f : Nat) (hf : f≤1) (step : 15=2*y+f) :
    y=7 ∧ f=1 := by
  omega

private theorem double_lower_eight
    (y f z : Nat) (hy : 4≤y) (step : z=2*y+f) :
    8≤z := by
  omega

private theorem prefix_four_residue
    (u x e : Nat) (hu : u≤1) (_hx : x≤18) (he : e≤1)
    (low : 10*u≤x+e ∧ x+e≤10*u+9)
    (step : 5=(4+u)%10+x%10) :
    (x+e)%10≤2 := by
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> omega

private theorem odd_one_eleven
    (y f z : Nat) (hy : y≤11) (hf : f≤1)
    (low : 10≤y+f ∧ y+f≤19)
    (step : z=(y+f)%10+y%10) :
    z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=9 := by
  rcases (show y=9 ∨ y=10 ∨ y=11 by omega) with rfl | rfl | rfl <;> omega

private theorem eleven_terminal
    (z w g t : Nat) (hw : w≤1) (hg : g≤1)
    (low : 10*w≤z+g ∧ z+g≤10*w+9)
    (choices : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=9)
    (lastChoices : t=4 ∨ t=9)
    (step : t=(11+w)%10+(z+1)%10) :
    z=2 ∧ w=0 ∧ t=4 := by
  rcases choices with rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases lastChoices with rfl | rfl
    all_goals omega

private theorem odd_one_two
    (y f : Nat) (hy : y≤11) (hf : f≤1)
    (low : 10≤y+f ∧ y+f≤19)
    (step : 2=(y+f)%10+y%10) :
    y=11 ∧ f=0 := by
  rcases (show y=9 ∨ y=10 ∨ y=11 by omega) with rfl | rfl | rfl <;> omega

private theorem eleven_residue_lower
    (s t : Nat) (step : 11=s+t%10) :
    2≤s := by
  omega

private theorem prefix_four_at_two
    (u x e : Nat) (hu : u≤1) (hx : x≤18) (he : e≤1)
    (low : 10*u≤x+e ∧ x+e≤10*u+9)
    (step : 5=(4+u)%10+x%10) (lower : 2≤(x+e)%10) :
    x=1 ∧ u=0 ∧ e=1 := by
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> omega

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
  have _low2 := low_quotient_band (a (i+2) 6+l (i+2) 6) (l (i+2) 5) q2
  clear h0 h1 h2 q0 q1 q2
  have residue : (a i 6+l i 6)%10≤1 :=
    prefix_two_residue b (l i 5) (a i 6) (l i 6)
      hb b05.2.1 b06.1 b06.2.1 low0 t05
  have upper : a (i+1) 6≤10 :=
    sum_mod_upper ((a i 6+l i 6)%10) (a i 7+h i 6)
      (a (i+1) 6) 1 residue t06
  have choices : a (i+2) 6=0 ∨ a (i+2) 6=1 ∨ a (i+2) 6=9 :=
    odd_one_small (a (i+1) 6) (l (i+1) 6) (a (i+2) 6)
      upper b16.2.1 low1 t16
  exact five_terminal_impossible (a (i+2) 6) (l (i+2) 5)
    b25.2.1 choices t25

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
  have residue : 4≤(a i 6+l i 6)%10 :=
    prefix_seven_residue b (l i 5) (a i 6) (l i 6)
      hb b05.2.1 b06.1 b06.2.1 low0 t05
  have lower : 4≤a (i+1) 6 :=
    sum_mod_lower ((a i 6+l i 6)%10) (a i 7+h i 6)
      (a (i+1) 6) 4 residue t06
  have linear : a (i+2) 6=2*a (i+1) 6+l (i+1) 6 :=
    odd_zero_linear (a (i+1) 6) (l (i+1) 6) (a (i+2) 6) low1.2 t16
  have lowerNext : 8≤a (i+2) 6 :=
    double_lower_eight (a (i+1) 6) (l (i+1) 6) (a (i+2) 6) lower linear
  obtain ⟨nextValue,nextCarry⟩ :=
    fourteen_terminal (a (i+2) 6) (l (i+2) 5) (l (i+2) 6)
      lowerNext b26.1 b25.2.1 b26.2.1 low2 t25
  obtain ⟨middleValue,middleInlet⟩ :=
    double_fifteen (a (i+1) 6) (l (i+1) 6) b16.2.1
      (by simpa only [nextValue] using linear)
  exact ⟨middleValue,middleInlet,nextValue,nextCarry⟩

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
  have residue : (a i 6+l i 6)%10≤2 :=
    prefix_four_residue (l i 5) (a i 6) (l i 6)
      b05.2.1 b06.1 b06.2.1 low0 t05
  have upper : a (i+1) 6≤11 :=
    sum_mod_upper ((a i 6+l i 6)%10) (a i 7+h i 6)
      (a (i+1) 6) 2 residue t06
  have choices : a (i+2) 6=0 ∨ a (i+2) 6=1 ∨ a (i+2) 6=2 ∨
      a (i+2) 6=3 ∨ a (i+2) 6=9 :=
    odd_one_eleven (a (i+1) 6) (l (i+1) 6) (a (i+2) 6)
      upper b16.2.1 low1 t16
  obtain ⟨nextValue,nextCarry,lastValue⟩ :=
    eleven_terminal (a (i+2) 6) (l (i+2) 5) (l (i+2) 6) (a (i+3) 5)
      b25.2.1 b26.2.1 low2 choices a3 t25
  obtain ⟨middleValue,middleInlet⟩ :=
    odd_one_two (a (i+1) 6) (l (i+1) 6) upper b16.2.1 low1
      (by simpa only [nextValue] using t16)
  have lower : 2≤(a i 6+l i 6)%10 :=
    eleven_residue_lower ((a i 6+l i 6)%10) (a i 7+h i 6)
      (by simpa only [middleValue] using t06)
  obtain ⟨firstValue,firstCarry,firstInlet⟩ :=
    prefix_four_at_two (l i 5) (a i 6) (l i 6)
      b05.2.1 b06.1 b06.2.1 low0 t05 lower
  exact ⟨firstValue,firstCarry,firstInlet,middleValue,middleInlet,nextValue,nextCarry,lastValue⟩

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
    by_cases hz : l 6 4=0
    · exfalso
      have ha5 : a 5 5=2 := by have := o5.1; omega
      have ha6 : a 6 5=5 := by omega
      have hl5 : l 5 5=1 := by have := o5.2; omega
      exact small_middle_impossible a l h r 4 (l 4 4)
        (by decide) (by decide) (r.bounds 4 (by decide) 4).2.1
        e4 ha5 ha6 a7 hl5
    · omega
  have b18 : l 18 4=1 := by
    have bb := (r.bounds 18 (by decide) 4).2.1
    by_cases hz : l 18 4=0
    · exfalso
      have ha17 : a 17 5=2 := by have := o17.1; omega
      have ha18 : a 18 5=5 := by omega
      have hl17 : l 17 5=1 := by have := o17.2; omega
      exact small_middle_impossible a l h r 16 (l 16 4)
        (by decide) (by decide) (r.bounds 16 (by decide) 4).2.1
        e16 ha17 ha18 a19 hl17
    · omega
  have b10 := next_one_impossible a l h r 8 (l 10 4)
    (by decide) (by decide) (r.bounds 10 (by decide) 4).2.1
    (by omega) o9.1
  have mid_a5 : a 5 5=7 := by have := o5.1; omega
  have mid_a6 : a 6 5=14 := by omega
  have mid_l5 : l 5 5=0 := by have := o5.2; omega
  have mid := middle_sixth_forced a l h r 4 (l 4 4)
    (by decide) (by decide) (r.bounds 4 (by decide) 4).2.1
    e4 mid_a5 mid_a6 a7 mid_l5
  have mid2_a17 : a 17 5=7 := by have := o17.1; omega
  have mid2_a18 : a 18 5=14 := by omega
  have mid2_l17 : l 17 5=0 := by have := o17.2; omega
  have mid2 := middle_sixth_forced a l h r 16 (l 16 4)
    (by decide) (by decide) (r.bounds 16 (by decide) 4).2.1
    e16 mid2_a17 mid2_a18 a19 mid2_l17
  have right_a9 : a 9 5=5 := by have := o9.1; omega
  have right_a10 : a 10 5=11 := by omega
  have right_l9 : l 9 5=1 := by have := o9.2; omega
  have right := right_bridge_forced a l h r 8
    (by decide) (by decide) (by omega) right_a9
    right_a10 o11.1 right_l9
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
