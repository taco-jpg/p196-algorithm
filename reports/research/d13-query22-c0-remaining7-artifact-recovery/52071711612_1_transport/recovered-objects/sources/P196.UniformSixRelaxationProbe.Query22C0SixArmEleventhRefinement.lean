import P196.UniformSixRelaxationProbe.Query22C0LaterEleventhScalar
import P196.UniformSixRelaxationProbe.Query22C0NineTailRefinement
import P196.UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift
import P196.UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts

/-! SAME-array SixProfile/x=5 depth-eleven intersections.
The actual bit is L(18,7). All low10 and depth-eleven update laws remain
in the explicit additional Boundary. The complete earlier middle/high
lifts and the existing nine-tail refinement are retained together.
The row8 middle-two alternatives follow its actual 11-to-5 update.
No low11 law, temporal seam, selected witness, or converse is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement
open Query22ThirdObservedLapTenthRules Query22C0HighPairContinuation
open Query22C0MiddlePairEleventhLift Query22C0HighPairEleventhLifts
open Query22C0NineTailRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def SixArmModes (A L : Nat → Nat → Nat) : Prop :=
  (L 12 10=0 ∧ A 11 11=3 ∧ L 11 11=L 18 7 ∧ A 12 11=6+L 18 7) ∨
  (L 12 10=1 ∧ A 11 11=7+L 18 7 ∧ L 11 11+L 18 7=1 ∧
    A 12 11=15+L 18 7)

def EarlierHigh (A H : Nat → Nat → Nat) : Prop :=
  (A 10 11=1 ∧ H 10 11=0) ∨ (A 10 11=10 ∧ H 10 11=1)

def SixPortModes (A L : Nat → Nat → Nat) : Prop :=
  (L 12 10=0 ∧ A 11 11=3 ∧ L 11 11=L 18 7 ∧ A 12 11=6+L 18 7 ∧
    (A 10 12+L 10 11=2 ∨ A 10 12+L 10 11=12)) ∨
  (L 12 10=1 ∧ A 11 11=7+L 18 7 ∧ L 11 11+L 18 7=1 ∧
    A 12 11=15+L 18 7 ∧
    (A 10 12+L 10 11=6+L 18 7 ∨ A 10 12+L 10 11=16+L 18 7))

def MiddleRowEightPorts (A L H : Nat → Nat → Nat) : Prop :=
  A 8 11=11 ∧ H 8 11=1 ∧
  ((L 8 11=0 ∧ (A 8 12=3 ∨ A 8 12=13)) ∨
    (L 8 11=1 ∧ (A 8 12=2 ∨ A 8 12=12)))

private theorem small_high (a b h : Nat) (_small : a≤8) (_bit : b≤1)
    (_eq : h=(a+b)/10) : h=0 := by
  omega

private theorem one_high (a b h : Nat) (_lower : 10≤a) (_upper : a≤18)
    (_bit : b≤1) (_eq : h=(a+b)/10) : h=1 := by
  omega

private theorem one_step_lifts (q t u : Nat) (_bound : q≤18) (bit : t≤1)
    (step : u=(1+t)%10+q%10) :
    q+t+1=u ∨ q+t+1=u+10 := by
  have first : (1+t)%10=1+t := Nat.mod_eq_of_lt (by omega)
  rw [first] at step
  have split := Nat.mod_add_div q 10
  have quotient : q/10=0 ∨ q/10=1 := by omega
  rcases quotient with zero | one
  · rw [zero] at split
    simp only [Nat.mul_zero,Nat.add_zero] at split
    exact Or.inl (by omega)
  · rw [one] at split
    simp only [Nat.mul_one] at split
    exact Or.inr (by omega)

private theorem ten_step_lifts (q t u : Nat) (_bound : q≤18) (bit : t≤1)
    (step : u=(10+t)%10+(q+1)%10) :
    q+t+1=u ∨ q+t+1=u+10 := by
  have first : (10+t)%10=t := by
    clear step
    omega
  rw [first] at step
  have split := Nat.mod_add_div (q+1) 10
  have quotient : (q+1)/10=0 ∨ (q+1)/10=1 := by omega
  rcases quotient with zero | one
  · rw [zero] at split
    simp only [Nat.mul_zero,Nat.add_zero] at split
    exact Or.inl (by omega)
  · rw [one] at split
    simp only [Nat.mul_one] at split
    exact Or.inr (by omega)

private theorem modes_with_residues {A L : Nat → Nat → Nat}
    (modes : SixArmModes A L)
    (levels : A 10 12+L 10 11+1=A 11 11 ∨
      A 10 12+L 10 11+1=A 11 11+10) : SixPortModes A L := by
  rcases modes with ⟨k,u,j,n⟩ | ⟨k,u,j,n⟩
  · exact Or.inl ⟨k,u,j,n,by rcases levels with low | high <;> omega⟩
  · exact Or.inr ⟨k,u,j,n,by rcases levels with low | high <;> omega⟩

private theorem middle_row_eight_scalar (q t : Nat) (_bound : q≤18)
    (bit : t≤1) (step : 5=(11+t)%10+(q+1)%10) :
    (t=0 ∧ (q=3 ∨ q=13)) ∨ (t=1 ∧ (q=2 ∨ q=12)) := by
  have first : (11+t)%10=1+t := by
    clear step
    omega
  rw [first] at step
  have split := Nat.mod_add_div (q+1) 10
  have quotient : (q+1)/10=0 ∨ (q+1)/10=1 := by omega
  have bits : t=0 ∨ t=1 := by omega
  rcases bits with zero | one
  · refine Or.inl ⟨zero,?_⟩
    rcases quotient with small | large
    · rw [small] at split
      simp only [Nat.mul_zero,Nat.add_zero] at split
      exact Or.inl (by omega)
    · rw [large] at split
      simp only [Nat.mul_one] at split
      exact Or.inr (by omega)
  · refine Or.inr ⟨one,?_⟩
    rcases quotient with small | large
    · rw [small] at split
      simp only [Nat.mul_zero,Nat.add_zero] at split
      exact Or.inl (by omega)
    · rw [large] at split
      simp only [Nat.mul_one] at split
      exact Or.inr (by omega)

/-- The existing SixProfile and the SAME-array nine-tail supplier determine
both later modes without identifying hidden data between observed laps. -/
theorem six_arm_late_modes {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (profile : SixProfile A L) (tail : Refinement A L H) : SixArmModes A L := by
  have a1210 : A 12 10=10 := profile.2.2.1
  have high12 : H 12 10=(A 12 10+H 12 9)/10 :=
    r.high 12 (by decide) 10 (by decide) (by decide)
  have h12 : H 12 10=1 := one_high 10 (H 12 9) (H 12 10)
    (by decide) (by decide) (r.bounds 12 (by decide) 9).2.2
    (by simpa only [a1210] using high12)
  have even12 : A 13 10=(A 12 10+L 12 10)%10+(A 12 11+H 12 10)%10 :=
    r.even 12 (by decide) (by decide) 10 (by decide) (by decide)
  have modes := Query22C0LaterEleventhScalar.later_twelve_modes
    (L 18 7) 10 (L 12 10) (A 12 11) (L 12 11)
    (r.bounds 18 (by decide) 7).2.1 (Or.inr rfl)
    (r.bounds 12 (by decide) 10).2.1 (r.bounds 12 (by decide) 11).2.1
    (r.bounds 12 (by decide) 11).1 (extra.low10 12 (by decide))
    (by simpa only [tail.tenth13,a1210,h12] using even12)
  have a1110 : A 11 10=5 := profile.1
  have l1110 : L 11 10=0 := profile.2.1
  have high11 : H 11 10=(A 11 10+H 11 9)/10 :=
    r.high 11 (by decide) 10 (by decide) (by decide)
  have h11 : H 11 10=0 := small_high 5 (H 11 9) (H 11 10)
    (by decide) (r.bounds 11 (by decide) 9).2.2
    (by simpa only [a1110] using high11)
  have odd11 : A 12 11=(A 11 11+L 11 11)%10+(A 11 11+H 11 10)%10 :=
    extra.odd11 11 (by decide) (by decide)
  exact Query22C0LaterEleventhScalar.six_preimages
    (L 18 7) (L 12 10) (A 12 11) (A 11 11) (L 11 11)
    (r.bounds 18 (by decide) 7).2.1 (r.bounds 11 (by decide) 11).2.1 modes
    (by simpa only [l1110] using (extra.low10 11 (by decide)))
    (by simpa only [h11,Nat.add_zero] using odd11)

/-- The actual m=1/10 branch fixes its high carry. Both branches preserve
the same two depth-twelve residue levels, correlated with the late mode. -/
theorem six_arm_earlier_ports {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (profile : SixProfile A L) (tail : Refinement A L H)
    (earlier : A 10 11=1 ∨ A 10 11=10) :
    EarlierHigh A H ∧ SixPortModes A L := by
  have modes := six_arm_late_modes r extra profile tail
  have high10 : H 10 11=(A 10 11+H 10 10)/10 := extra.high11 10 (by decide)
  have even10 : A 11 11=(A 10 11+L 10 11)%10+(A 10 12+H 10 11)%10 :=
    extra.even11 10 (by decide) (by decide)
  rcases earlier with one | ten
  · have h10 : H 10 11=0 := small_high 1 (H 10 10) (H 10 11)
      (by decide) (r.bounds 10 (by decide) 10).2.2
      (by simpa only [one] using high10)
    have levels := one_step_lifts (A 10 12) (L 10 11) (A 11 11)
      (r.bounds 10 (by decide) 12).1 (r.bounds 10 (by decide) 11).2.1
      (by simpa only [one,h10,Nat.add_zero] using even10)
    exact ⟨Or.inl ⟨one,h10⟩,modes_with_residues modes levels⟩
  · have h10 : H 10 11=1 := one_high 10 (H 10 10) (H 10 11)
      (by decide) (by decide) (r.bounds 10 (by decide) 10).2.2
      (by simpa only [ten] using high10)
    have levels := ten_step_lifts (A 10 12) (L 10 11) (A 11 11)
      (r.bounds 10 (by decide) 12).1 (r.bounds 10 (by decide) 11).2.1
      (by simpa only [ten,h10] using even10)
    exact ⟨Or.inr ⟨ten,h10⟩,modes_with_residues modes levels⟩

/-- The middle-two long lift is 11 at row8. Its actual update to 5 gives
the correlated 3/13 or 2/12 alternatives; neither zero nor ten is inserted. -/
theorem middle_two_row_eight_ports {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (az : A 9 10=2) (lift : TwoLiftProfile A L) : MiddleRowEightPorts A L H := by
  have long : A 8 11=A 9 10+9 :=
    Query22TenthRightCarryZeroBoundary.right_carry_zero_with_low_ten c0
      (r.bounds 8 (by decide) 11).2.1 (extra.low10 8 (by decide))
  have a811 : A 8 11=11 := by simpa only [az] using long
  have high8 : H 8 11=(A 8 11+H 8 10)/10 := extra.high11 8 (by decide)
  have h811 : H 8 11=1 := one_high 11 (H 8 10) (H 8 11)
    (by decide) (by decide) (r.bounds 8 (by decide) 10).2.2
    (by simpa only [a811] using high8)
  have a911 : A 9 11=5 := lift.1
  have even8 : A 9 11=(A 8 11+L 8 11)%10+(A 8 12+H 8 11)%10 :=
    extra.even11 8 (by decide) (by decide)
  have ports := middle_row_eight_scalar (A 8 12) (L 8 11)
    (r.bounds 8 (by decide) 12).1 (r.bounds 8 (by decide) 11).2.1
    (by simpa only [a911,a811,h811] using even8)
  exact ⟨a811,h811,ports⟩

def MiddleTwoSixProfile (A L H : Nat → Nat → Nat) : Prop :=
  A 9 10=2 ∧ L 9 10=0 ∧ SixProfile A L ∧ TwoLiftProfile A L ∧
  Refinement A L H ∧ H 10 11=1 ∧ SixPortModes A L ∧ MiddleRowEightPorts A L H

/-- The complete earlier middle-two lift, SixProfile and nine-tail remain
on the identical arrays with the explicit additional Boundary. -/
theorem observed_middle_two_six_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0)
    (az : A 9 10=2) (lf : L 9 10=0) : MiddleTwoSixProfile A L H := by
  have middle := observed_c0_middle_pair_eleventh r extra values inlets zero
    (Or.inl ⟨az,lf⟩)
  rcases middle with ⟨_two,_lf,profile,lift⟩ | ⟨four,_lf,_profile,_lift⟩
  · have tail := observed_six_eight_nine_tail_refinement r values inlets (Or.inl profile)
    have earlier : A 10 11=10 := lift.2.2.1
    obtain ⟨high,ports⟩ := six_arm_earlier_ports r extra profile tail (Or.inr earlier)
    have h10 : H 10 11=1 := by
      rcases high with ⟨one,_h⟩ | ⟨_ten,h⟩
      · omega
      · exact h
    have c0 := Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary
      r values inlets zero
    exact ⟨az,lf,profile,lift,tail,h10,ports,
      middle_two_row_eight_ports r extra c0 az lift⟩
  · omega

def HighSixProfile (A L H : Nat → Nat → Nat) : Prop :=
  A 9 10=6 ∧ L 9 10=1 ∧ SixProfile A L ∧ SixLifts A L ∧
  Refinement A L H ∧ EarlierHigh A H ∧ SixPortModes A L

/-- Both complete high-six earlier lifts survive with their own actual
high carry and the correlated later modes/residue alternatives. -/
theorem observed_high_six_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0)
    (az : A 9 10=6) (lf : L 9 10=1) : HighSixProfile A L H := by
  have high := observed_c0_high_pair_eleventh_lifts r values inlets zero
    (Or.inr (Or.inl ⟨az,lf⟩)) extra
  rcases high with ⟨five,_lf,_profile,_lifts⟩ | ⟨_six,_lf,profile,lifts⟩ |
    ⟨seven,_lf,_profile,_lifts⟩ | ⟨eight,_lf,_profile,_lifts⟩
  · omega
  · have tail := observed_six_eight_nine_tail_refinement r values inlets (Or.inl profile)
    have earlier : A 10 11=1 ∨ A 10 11=10 := by
      rcases lifts with ⟨_a,_l,m,_k⟩ | ⟨_a,_l,m,_k⟩
      · exact Or.inl m
      · exact Or.inr m
    obtain ⟨h10,ports⟩ := six_arm_earlier_ports r extra profile tail earlier
    exact ⟨az,lf,profile,lifts,tail,h10,ports⟩
  · omega
  · omega

#print axioms UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement.six_arm_late_modes
#print axioms UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement.six_arm_earlier_ports
#print axioms UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement.middle_two_row_eight_ports
#print axioms UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement.observed_middle_two_six_refinement
#print axioms UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement.observed_high_six_refinement
end UniformSixRelaxationProbe.Query22C0SixArmEleventhRefinement
