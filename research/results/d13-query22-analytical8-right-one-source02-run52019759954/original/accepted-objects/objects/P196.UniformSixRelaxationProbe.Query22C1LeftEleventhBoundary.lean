import P196.UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded

/-! Four necessary C1 left depth11 boundary cases on the SAME arrays.
The right two-mode result and the earlier LeftCases are reused. The extra
low10 and odd11 laws remain explicit through the same-witness Boundary.
No hidden period, selected witness, or whole C1 exclusion is asserted. -/
namespace UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem scalar_high_zero (b q : Nat) (hb : b≤1)
    (high : q=(1+5*b+1)/10) : q=0 := by
  omega

private theorem scalar_high_one (p q : Nat) (hp : p≤1)
    (high : q=(16+p)/10) : q=1 := by
  omega

private theorem scalar_odd_balance (t E x f s q : Nat)
    (_ht : t≤1) (hx : x≤18) (hf : f≤1) (hq : q≤1)
    (ports : E+t=1) (low : E=(x+f)/10)
    (step : s=(x+f)%10+(x+q)%10) (outputs : s=5 ∨ s=14) :
    s+20=2*x+20*t+f+q := by
  by_cases nine : x=9
  · rcases outputs with five | fourteen
    · omega
    · omega
  · by_cases small : x≤8
    · have Ezero : E=0 := by omega
      have tone : t=1 := by omega
      have first : (x+f)%10=x+f := Nat.mod_eq_of_lt (by omega)
      have second : (x+q)%10=x+q := Nat.mod_eq_of_lt (by omega)
      omega
    · have lower : 10≤x := by omega
      have Eone : E=1 := by omega
      have tzero : t=0 := by omega
      have first : (x+f)%10+10=x+f := by omega
      have second : (x+q)%10+10=x+q := by omega
      omega

private theorem scalar_modes_zero (t x f s : Nat) (hf : f≤1)
    (outputs : s=5 ∨ s=14) (balance : s+20=2*x+20*t+f+0) :
    (s=5 ∧ x+10*t=12 ∧ f=1) ∨ (s=14 ∧ x+10*t=17 ∧ f=0) := by
  rcases outputs with five | fourteen
  · exact Or.inl ⟨five,by omega,by omega⟩
  · exact Or.inr ⟨fourteen,by omega,by omega⟩

private theorem scalar_modes_one (t x f s : Nat) (hf : f≤1)
    (outputs : s=5 ∨ s=14) (balance : s+20=2*x+20*t+f+1) :
    (s=5 ∧ x+10*t=12 ∧ f=0) ∨ (s=14 ∧ x+10*t=16 ∧ f=1) := by
  rcases outputs with five | fourteen
  · exact Or.inl ⟨five,by omega,by omega⟩
  · exact Or.inr ⟨fourteen,by omega,by omega⟩

private theorem left_one_anchors {A L H : Nat → Nat → Nat}
    (p : Query22TenthEleventhTailRefinement.Profile A L H)
    (one : L 9 9=1) :
    (L 7 9=0 ∧ H 7 9=1 ∧ A 7 10=1+5*L 8 9 ∧ L 7 10+L 8 9=1) ∨
    (L 7 9=1 ∧ L 8 9=1 ∧ A 7 10=16 ∧ L 7 10+H 7 9=1) := by
  rcases p.2.2.2.2 with ⟨Bzero,_Cone,pone,xform,ports⟩ |
    ⟨Bone,bone,_jform,ports,cases_x⟩
  · exact Or.inl ⟨Bzero,pone,xform,ports⟩
  · rcases cases_x with ⟨Czero,_xnine,_pzero⟩ | xform
    · have impossible : (0 : Nat)=1 := Czero.symm.trans one
      cases impossible
    · exact Or.inr ⟨Bone,bone,by simpa only [one] using xform,ports⟩

def LeftEleventhProfile (A L H : Nat → Nat → Nat) : Prop :=
  L 7 9≤1 ∧ L 8 9≤1 ∧ H 7 9≤1 ∧ A 7 11≤18 ∧ L 7 11≤1 ∧
  ((L 7 9=0 ∧ H 7 9=1 ∧ L 7 10+L 8 9=1 ∧ H 7 10=0 ∧
      ((A 8 11=5 ∧ A 7 11+10*L 8 9=12 ∧ L 7 11=1) ∨
        (A 8 11=14 ∧ A 7 11+10*L 8 9=17 ∧ L 7 11=0))) ∨
    (L 7 9=1 ∧ L 8 9=1 ∧ L 7 10+H 7 9=1 ∧ H 7 10=1 ∧
      ((A 8 11=5 ∧ A 7 11+10*H 7 9=12 ∧ L 7 11=0) ∨
        (A 8 11=14 ∧ A 7 11+10*H 7 9=16 ∧ L 7 11=1))))

/-- Four left boundary cases under the same-array right two-mode profile. -/
theorem c1_left_eleventh_boundary_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (profile : Query22TenthEleventhTailRefinement.Profile A L H)
    (one : L 9 9=1)
    (modes : Query22RightCarryFourteenExcluded.TwoModes A L) :
    LeftEleventhProfile A L H := by
  have Bbit : L 7 9≤1 := (r.bounds 7 (by decide) 9).2.1
  have bbit : L 8 9≤1 := (r.bounds 8 (by decide) 9).2.1
  have pbit : H 7 9≤1 := (r.bounds 7 (by decide) 9).2.2
  have xbound : A 7 11≤18 := (r.bounds 7 (by decide) 11).1
  have fbit : L 7 11≤1 := (r.bounds 7 (by decide) 11).2.1
  have outputs : A 8 11=5 ∨ A 8 11=14 := by
    rcases modes.2.2.2.2 with ⟨five,_ezero⟩ | ⟨fourteen,_eone⟩
    · exact Or.inl five
    · exact Or.inr fourteen
  have low710 : L 7 10=(A 7 11+L 7 11)/10 :=
    extra.low10 7 (by decide)
  have odd711 : A 8 11=(A 7 11+L 7 11)%10+(A 7 11+H 7 10)%10 :=
    extra.odd11 7 (by decide) (by decide)
  have high710 : H 7 10=(A 7 10+H 7 9)/10 :=
    r.high 7 (by decide) 10 (by decide) (by decide)
  refine ⟨Bbit,bbit,pbit,xbound,fbit,?_⟩
  rcases left_one_anchors profile one with ⟨Bzero,pone,a710,ports⟩ |
    ⟨Bone,bone,a710,ports⟩
  · have h710 : H 7 10=0 :=
      scalar_high_zero (L 8 9) (H 7 10) bbit
        (by simpa only [a710,pone] using high710)
    have balance : A 8 11+20=2*A 7 11+20*L 8 9+L 7 11+0 :=
      scalar_odd_balance (L 8 9) (L 7 10) (A 7 11) (L 7 11) (A 8 11) 0
        bbit xbound fbit (by decide) ports low710
        (by simpa only [h710] using odd711) outputs
    exact Or.inl ⟨Bzero,pone,ports,h710,
      scalar_modes_zero (L 8 9) (A 7 11) (L 7 11) (A 8 11)
        fbit outputs balance⟩
  · have h710 : H 7 10=1 :=
      scalar_high_one (H 7 9) (H 7 10) pbit
        (by simpa only [a710] using high710)
    have balance : A 8 11+20=2*A 7 11+20*H 7 9+L 7 11+1 :=
      scalar_odd_balance (H 7 9) (L 7 10) (A 7 11) (L 7 11) (A 8 11) 1
        pbit xbound fbit (by decide) ports low710
        (by simpa only [h710] using odd711) outputs
    exact Or.inr ⟨Bone,bone,ports,h710,
      scalar_modes_one (H 7 9) (A 7 11) (L 7 11) (A 8 11)
        fbit outputs balance⟩

/-- Actual overlapping observations supply the earlier profiles; the extra
same-witness Boundary and positive right carry remain explicit hypotheses. -/
theorem observed_c1_left_eleventh_boundary {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (one : L 9 9=1)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) :
    LeftEleventhProfile A L H := by
  have profile : Query22TenthEleventhTailRefinement.Profile A L H :=
    (Query22TenthEleventhTailRefinement.observed_tenth_eleventh_tail_profile
      r values inlets).1
  have modes : Query22RightCarryFourteenExcluded.TwoModes A L :=
    Query22RightCarryFourteenExcluded.observed_right_carry_two_modes
      r values inlets one extra
  exact c1_left_eleventh_boundary_core r extra profile one modes

#print axioms UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary.c1_left_eleventh_boundary_core
#print axioms UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary.observed_c1_left_eleventh_boundary
end UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary
