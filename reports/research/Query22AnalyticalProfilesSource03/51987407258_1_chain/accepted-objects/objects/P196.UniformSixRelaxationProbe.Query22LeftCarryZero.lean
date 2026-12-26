import P196.UniformSixRelaxationProbe.Query22LeftSixthRigidity

/-! Both actual left fourth-depth carries vanish on the SAME observed arrays.
This new argument retains L(4,5)=1 and reaches depth eight. The earlier
withdrawn argument that ignored that alternative is not reused.
No selected finite witness, hidden period, or physical realization is used. -/
namespace UniformSixRelaxationProbe.Query22LeftCarryZero
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
open Query22TwoLapTwentyFourRules

private theorem second_sixth
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (a24 : A 2 4=0) (a25 : A 2 5=6+9*L 2 4) (a35 : A 3 5=15) :
    A 2 6=9+9*L 2 5 ∧ H 2 6=L 2 5 ∧ L 2 6≤L 2 5 := by
  have b23 := r.bounds 2 (by decide) 3
  have b24 := r.bounds 2 (by decide) 4
  have b25 := r.bounds 2 (by decide) 5
  have b26 := r.bounds 2 (by decide) 6
  have high24 : H 2 4=(A 2 4+H 2 3)/10 :=
    r.high 2 (by decide) 4 (by decide) (by decide)
  have high25 : H 2 5=(A 2 5+H 2 4)/10 :=
    r.high 2 (by decide) 5 (by decide) (by decide)
  have high26 : H 2 6=(A 2 6+H 2 5)/10 :=
    r.high 2 (by decide) 6 (by decide) (by decide)
  have low25 : L 2 5=(A 2 6+L 2 6)/10 :=
    r.low 2 (by decide) 5 (by decide) (by decide)
  have even25 : A 3 5=(A 2 5+L 2 5)%10+(A 2 6+H 2 5)%10 :=
    r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
  have h24 : H 2 4=0 := by
    rw [a24] at high24
    omega
  have pbit : L 2 4=0 ∨ L 2 4=1 := by omega
  have ebit : L 2 5=0 ∨ L 2 5=1 := by omega
  have h25 : H 2 5=L 2 4 := by
    rw [a25,h24] at high25
    rcases pbit with hp | hp <;> omega
  rw [a25,h25,a35] at even25
  have derived : A 2 6=9+9*L 2 5 ∧ L 2 4≤L 2 5 ∧
      L 2 6≤L 2 5 := by
    rcases pbit with hp | hp
    all_goals
      rcases ebit with he | he
      all_goals
        refine ⟨?_,?_,?_⟩ <;> omega
  have h26 : H 2 6=L 2 5 := by
    rw [derived.1,h25] at high26
    rcases pbit with hp | hp
    all_goals
      rcases ebit with he | he
      all_goals omega
  exact ⟨derived.1,h26,derived.2.2⟩

private theorem second_seventh
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (a26 : A 2 6=9+9*L 2 5) (h26 : H 2 6=L 2 5)
    (fle : L 2 6≤L 2 5) (a36 : A 3 6=16) :
    A 2 7=7+9*L 2 6 ∧ H 2 7=L 2 6 := by
  have b25 := r.bounds 2 (by decide) 5
  have b26 := r.bounds 2 (by decide) 6
  have b27 := r.bounds 2 (by decide) 7
  have low26 : L 2 6=(A 2 7+L 2 7)/10 :=
    r.low 2 (by decide) 6 (by decide) (by decide)
  have even26 : A 3 6=(A 2 6+L 2 6)%10+(A 2 7+H 2 6)%10 :=
    r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
  have high27 : H 2 7=(A 2 7+H 2 6)/10 :=
    r.high 2 (by decide) 7 (by decide) (by decide)
  rw [a26,h26,a36] at even26
  have ebit : L 2 5=0 ∨ L 2 5=1 := by omega
  have fbit : L 2 6=0 ∨ L 2 6=1 := by omega
  have a27 : A 2 7=7+9*L 2 6 := by
    rcases ebit with he | he
    all_goals
      rcases fbit with hf | hf
      all_goals omega
  have h27 : H 2 7=L 2 6 := by
    rw [a27,h26] at high27
    rcases ebit with he | he
    all_goals
      rcases fbit with hf | hf
      all_goals omega
  exact ⟨a27,h27⟩

private theorem second_eighth
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (a27 : A 2 7=7+9*L 2 6) (h27 : H 2 7=L 2 6)
    (a37 : A 3 7=10) :
    A 2 8=3+9*L 2 7 := by
  have b26 := r.bounds 2 (by decide) 6
  have b27 := r.bounds 2 (by decide) 7
  have b28 := r.bounds 2 (by decide) 8
  have low27 : L 2 7=(A 2 8+L 2 8)/10 :=
    r.low 2 (by decide) 7 (by decide) (by decide)
  have even27 : A 3 7=(A 2 7+L 2 7)%10+(A 2 8+H 2 7)%10 :=
    r.even 2 (by decide) (by decide) 7 (by decide) (by decide)
  rw [a27,h27,a37] at even27
  have fbit : L 2 6=0 ∨ L 2 6=1 := by omega
  have gbit : L 2 7=0 ∨ L 2 7=1 := by omega
  rcases fbit with hf | hf
  all_goals
    rcases gbit with hg | hg
    all_goals omega

private theorem third_eighth
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (a37 : A 3 7=10) (h36 : H 3 6=1) (l37 : L 3 7=1)
    (a48 : A 4 8=9) :
    A 3 8=14 := by
  have b38 := r.bounds 3 (by decide) 8
  have high37 : H 3 7=(A 3 7+H 3 6)/10 :=
    r.high 3 (by decide) 7 (by decide) (by decide)
  have low37 : L 3 7=(A 3 8+L 3 8)/10 :=
    r.low 3 (by decide) 7 (by decide) (by decide)
  have odd38 : A 4 8=(A 3 8+L 3 8)%10+(A 3 8+H 3 7)%10 :=
    r.odd 3 (by decide) (by decide) 8 (by decide) (by decide)
  have h37 : H 3 7=1 := by
    rw [a37,h36] at high37
    omega
  rw [l37] at low37
  rw [a48,h37] at odd38
  omega

/-- Both actual left fourth-depth carries vanish on the observed two laps. -/
theorem left_fourth_carries_zero
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Query22TwoLapFiniteModel.Values A)
    (inlets : Query22TwoLapFiniteModel.Inlets L) :
    L 2 4=0 ∧ L 4 4=0 := by
  have qbound : L 4 4≤1 := (r.bounds 4 (by decide) 4).2.1
  have qzero : L 4 4=0 := by
    by_cases hq : L 4 4=0
    · exact hq
    · exfalso
      have qone : L 4 4=1 := by omega
      obtain ⟨_,_,a36,_,h36,a37,l37⟩ :=
        Query22LeftSixthRigidity.left_sixth_rigidity A L H r values inlets
      have av36 : A 3 6=16 := by omega
      have av37 : A 3 7=10 := by omega
      have hv36 : H 3 6=1 := by omega
      have lv37 : L 3 7=1 := by omega
      obtain ⟨fourth,_⟩ :=
        Query22FourthDepthNecessity.fourth_depth_forced A L H r values inlets
      have av24 : A 2 4=0 := fourth.2.2.1
      obtain ⟨ev,od⟩ :=
        Query22FifthDepthProfile.fifth_depth_profile A L H r values inlets
      have av25 : A 2 5=6+9*L 2 4 := ev.2.1
      have av35 : A 3 5=15 := by
        have := od.2.1.1
        omega
      obtain ⟨_,_,eighth⟩ :=
        Query22SeventhEighthProfile.seventh_eighth_profile A L H r values inlets
      have av48 : A 4 8=9 := eighth.1
      obtain ⟨av26,hv26,fle⟩ := second_sixth A L H r av24 av25 av35
      obtain ⟨av27,hv27⟩ := second_seventh A L H r av26 hv26 fle av36
      have av28 := second_eighth A L H r av27 hv27 av37
      have av38 := third_eighth A L H r av37 hv36 lv37 av48
      have b27 := (r.bounds 2 (by decide) 7).2.1
      have b28 := (r.bounds 2 (by decide) 8).2.1
      have even28 : A 3 8=(A 2 8+L 2 8)%10+(A 2 9+H 2 8)%10 :=
        r.even 2 (by decide) (by decide) 8 (by decide) (by decide)
      rw [av38,av28] at even28
      have gbit : L 2 7=0 ∨ L 2 7=1 := by omega
      rcases gbit with hg | hg <;> omega
  have ordered :=
    (Query22LeftCarryOrder.left_carries_ordered A L H r values inlets).1
  exact ⟨by omega,qzero⟩

#print axioms UniformSixRelaxationProbe.Query22LeftCarryZero.left_fourth_carries_zero
end UniformSixRelaxationProbe.Query22LeftCarryZero
