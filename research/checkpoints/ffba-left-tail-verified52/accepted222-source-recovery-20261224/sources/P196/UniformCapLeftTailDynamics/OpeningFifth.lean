import P196.UniformCapLeftTailDynamics.FourthTail
import P196.UniformLeftTemporal.Returning
import P196.UniformCapLeftTailDynamics.OpeningThirdPhaseOne

/-! A local physical obstruction for the opening triple (6,12,8).
The actual inward carry after its preceding prefix must be one.  Together
with the preceding phase-zero fourth-output equation, this restricts the
actual fifth root coefficient to 9 or 18, at arbitrary preceding width.
No finite census, head restriction, charge restriction, or shorter cap
period is used. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem opening_split_last (A : List Nat) (h : A≠[]) :
    A=A.dropLast++[A.getLastD 0] := by
  have he := List.dropLast_concat_getLast h
  simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast h,
    Option.getD_some] using he.symm

/-- The shared row2 third coefficient 13, together with its exact pair,
cannot reach the required phase6 scalar residue through these four actual
alignment/crop choices.  Every omitted inward carry remains bounded but
otherwise arbitrary; no enumeration is used. -/
private theorem opening_pair_chain_obstruction
    {k2 w3 k3 w4 k4 w5 k5 z3 x3 z4 x4 z5 x5 z6 x6 : Nat}
    (h2 : TwoTailStep true false 8 4 17 13 k2 z3 x3)
    (h3 : TwoTailStep false false 16 z3 x3 w3 k3 z4 x4)
    (h4 : TwoTailStep true false 14 z4 x4 w4 k4 z5 x5)
    (h5 : TwoTailStep false false 10 z5 x5 w5 k5 z6 x6)
    (h6 : x6%9=2) : False := by
  dsimp only [TwoTailStep] at h2
  rcases h2 with ⟨_,_,_,_,hk2,_,_,_,hx3,hz3⟩
  have hx3' := hx3 rfl
  change x3=(17+(4+(13+k2)/10)/10)%10+5 at hx3'
  change z3=(4+(13+k2)/10)%10+3 at hz3
  have ha2 : (13+k2)/10=1 := by omega
  have hz3' : z3=8 := by omega
  have hx3'' : x3=12 := by omega
  rw [hz3',hx3''] at h3
  dsimp only [TwoTailStep] at h3
  rcases h3 with ⟨_,_,_,hw3,hk3,_,_,_,hx4,hz4⟩
  let a := (w3+k3)/10
  have ha : a≤1 := by dsimp [a]; omega
  have hx4' := hx4 rfl
  change x4=(12+(8+(w3+k3)/10)/10)%10+3 at hx4'
  change z4=(8+(w3+k3)/10)%10+9 at hz4
  have hz4' : z4=17+a := by dsimp [a]; omega
  have hx4'' : x4=5 := by omega
  rw [hz4',hx4''] at h4
  dsimp only [TwoTailStep] at h4
  rcases h4 with ⟨_,_,_,hw4,hk4,_,_,_,hx5,_⟩
  have hx5' := hx5 rfl
  change x5=(5+(17+a+(w4+k4)/10)/10)%10+(17+a)%10 at hx5'
  have ha4 : (w4+k4)/10≤1 := by omega
  have hb4 : (17+a+(w4+k4)/10)/10=1 := by omega
  have hx5'' : x5=13+a := by omega
  rw [hx5''] at h5
  dsimp only [TwoTailStep] at h5
  rcases h5 with ⟨_,hz5,_,hw5,hk5,_,_,_,hx6,_⟩
  have hx6' := hx6 rfl
  change x6=(13+a+(z5+(w5+k5)/10)/10)%10+(13+a+1)%10 at hx6'
  have ha5 : (w5+k5)/10≤1 := by omega
  have hb5 : (z5+(w5+k5)/10)/10≤1 := by omega
  have hlow : 7≤x6 := by omega
  have hhigh : x6≤10 := by omega
  omega

private theorem opening_phase6_residue (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hwidth : 1≤(Q 0).length) :
    tail0 (Q 6)%9=2 := by
  have hw := returning_left_constant_width 0 Q h
  have hw6 : 1≤(Q 6).length := by rw [hw 6 (by decide)]; exact hwidth
  have hne : Q 6≠[] := by intro he; simp [he] at hw6
  have hsplit := opening_split_last (Q 6) hne
  have hc6 := h 6 (by decide)
  change Accept (leftFrame (tableFrame 6) 0 2 4)
    (Q 6++[2,2]) (Q 7++[4,4]) at hc6
  rw [hsplit] at hc6
  have hc6' : Accept (leftFrame (tableFrame 6) 0 2 4)
      ((Q 6).dropLast++[tail0 (Q 6),2,2])
      (Q 7++List.replicate 2 (2*((2+2/10)%10))) := by
    simpa only [tail0,List.append_assoc,List.cons_append,List.nil_append,
      List.replicate_succ,List.replicate_zero] using hc6
  have hf := table_shape 6 (by decide)
  have hfields :
      (tableFrame 6).highLeft0.length=1 ∧
      (tableFrame 6).highLeft1.length=1 ∧
      (tableFrame 6).highRight0=[] ∧
      (tableFrame 6).targetLeft=[] ∧
      (tableFrame 6).targetRight.length=1 := by decide +kernel
  obtain ⟨hH0,hH1,hR0,hTL,hTR⟩ := hfields
  have hr := N76UniformCapGluing.LeftTail.shifted_accept_tail
    (leftFrame (tableFrame 6) 0 2 4) (Q 6).dropLast (Q 7) 2 (tail0 (Q 6))
    (by exact Or.inl rfl) hf.lowIn rfl rfl rfl hH0 hH1
    (by simp only [leftFrame,hR0,List.length_nil,List.replicate_zero])
    (by simp only [leftFrame,hR0,List.length_nil,List.replicate_zero])
    hTL
    (by change List.replicate (tableFrame 6).targetRight.length 4=[4]; rw [hTR]; rfl)
    hc6'
  simpa only using hr.1

/-- For the actual opening triple (6,12,8), the exit of its entire
preceding prefix must be one.  Root width at least four guarantees every
coefficient used in the third-column extraction actually exists. -/
theorem returning_left_opening_third_inlet_one (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hwidth : 4≤(Q 0).length)
    (R : List Nat) (hQ1 : Q 1=R++[6,12,8]) :
    exitCarry R (tableFrame 1).lowIn=1 := by
  have hc1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at hc1
  rw [hQ1] at hc1
  have hpR : bounded R := by
    intro a ha
    exact hc1.1 a (List.mem_append_left _ (List.mem_append_left _ ha))
  have hf1 := table_shape 1 (by decide)
  have hk := exit_bound R (tableFrame 1).lowIn hf1.lowIn hpR
  apply Classical.byContradiction
  intro hnot
  have hk0 : exitCarry R (tableFrame 1).lowIn=0 := by omega
  have htriple := returning_phase1_triple Q h hwidth R 6 hQ1
  dsimp only at htriple
  rw [hk0] at htriple
  have hw2third : tail2 (Q 2)=13 := by simpa only using htriple.1
  have hz2 : tail1 (Q 2)=4 := by simpa only using htriple.2.1
  have hx2 : tail0 (Q 2)=17 := htriple.2.2
  have hp2 := returning_left_two_tail 0 Q h (by omega) 2 (by decide)
  change TwoTailStep true false 8 (tail1 (Q 2)) (tail0 (Q 2)) (tail2 (Q 2))
    (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 3)) (tail0 (Q 3)) at hp2
  rw [hz2,hx2,hw2third] at hp2
  have hp3 := returning_left_two_tail 0 Q h (by omega) 3 (by decide)
  change TwoTailStep false false 16 (tail1 (Q 3)) (tail0 (Q 3)) (tail2 (Q 3))
    (exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)
    (tail1 (Q 4)) (tail0 (Q 4)) at hp3
  have hp4 := returning_left_two_tail 0 Q h (by omega) 4 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 4)) (tail0 (Q 4)) (tail2 (Q 4))
    (exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)
    (tail1 (Q 5)) (tail0 (Q 5)) at hp4
  have hp5 := returning_left_two_tail 0 Q h (by omega) 5 (by decide)
  change TwoTailStep false false 10 (tail1 (Q 5)) (tail0 (Q 5)) (tail2 (Q 5))
    (exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn)
    (tail1 (Q 6)) (tail0 (Q 6)) at hp5
  exact opening_pair_chain_obstruction hp2 hp3 hp4 hp5
    (opening_phase6_residue Q h (by omega))

/-- An arbitrary preceding prefix cannot evade the local fifth-cell cut.
The full-return premise supplies all actual rows and constant width; the
explicit opening triple is retained as a premise, not independently
reproved.  No head or alternating-charge condition is needed. -/
theorem returning_left_opening_fifth_domain (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P R : List Nat) (n : Nat)
    (hQ0 : Q 0=P++[n,0,6,6,2]) (hQ1 : Q 1=R++[6,12,8]) :
    n=9 ∨ n=18 := by
  have hwidth : 5≤(Q 0).length := by
    rw [hQ0]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hk := returning_left_opening_third_inlet_one Q h (by omega) R hQ1
  have hw := returning_left_constant_width 0 Q h
  have hw1 : 5≤(Q 1).length := by rw [hw 1 (by decide)]; exact hwidth
  have hRlen : 1≤R.length := by
    have he := congrArg List.length hQ1
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  have hRne : R≠[] := by intro he; simp [he] at hRlen
  have hR := opening_split_last R hRne
  have hQ1four : Q 1=R.dropLast++[R.getLastD 0,6,12,8] := by
    calc
      Q 1=R++[6,12,8] := hQ1
      _=(R.dropLast++[R.getLastD 0])++[6,12,8] :=
        congrArg (fun A : List Nat => A++[6,12,8]) hR
      _=R.dropLast++[R.getLastD 0,6,12,8] := by
        simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hc0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at hc0
  rw [hQ0,hQ1four] at hc0
  have hc0' : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[n,0,6,6,2,2,2])
      (R.dropLast++[R.getLastD 0,6,12,8,4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc0
  have hn : n≤18 := hc0'.1 n (by simp)
  have hp : bounded P := by
    intro a ha
    exact hc0'.1 a (List.mem_append_left _ ha)
  have hf0 := table_shape 0 (by decide)
  have ha0 := exit_bound P (tableFrame 0).lowIn hf0.lowIn hp
  have hbeta0 : (n+exitCarry P (tableFrame 0).lowIn)/10≤1 := by omega
  have hr0 : ∀ a, a≤1 → (2+a)/10=0 := by intro a ha; omega
  have hfour := accepted_left_fourth_tail (tableFrame 0) true false P R.dropLast
    2 0 2 n 0 6 6 2 (R.getLastD 0) 6 12 8
    hf0 (by decide) hr0 (by decide) (by decide +kernel) (by decide +kernel) hc0'
  change R.getLastD 0=(0+(n+exitCarry P (tableFrame 0).lowIn)/10)%10+n%10 at hfour
  simp only [Nat.zero_add] at hfour
  have hvalue : R.getLastD 0=(n+exitCarry P (tableFrame 0).lowIn)/10+n%10 := by omega
  have hc1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at hc1
  rw [hQ1four] at hc1
  have hp1 : bounded R.dropLast := by
    intro a ha
    exact hc1.1 a (List.mem_append_left _ (List.mem_append_left _ ha))
  have hf1 := table_shape 1 (by decide)
  have ha1 := exit_bound R.dropLast (tableFrame 1).lowIn hf1.lowIn hp1
  have hex := congrArg (fun A : List Nat => exitCarry A (tableFrame 1).lowIn) hR
  simp only [exit_append,exitCarry] at hex
  have hv : 9≤R.getLastD 0 := by omega
  by_cases hn10 : n<10
  · left
    omega
  · right
    omega

#print axioms returning_left_opening_third_inlet_one
#print axioms returning_left_opening_fifth_domain
end UniformCapLeftTailDynamics
