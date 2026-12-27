import P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoFourHeads

/-!
SOURCE ONLY, UNCOMPILED.
One SAME right-anchored eighteen interval at margin two supplies the
actual phase-six lift and phase-seven entry scans. The crop-seam clamp
reduces its first two phase-eight coefficients to eight correlated
fibers. The separate actual-clock foundation excludes seven fibers.
Only the explicitly necessary five/fourteen prefix, residue five and
odd interval length remain. No interval occurrence or realization is
asserted, and no graph census or accepted-proof replay is performed.
-/
namespace NeutralNineCap.EightBulkMarginTwoSeamResidualProfile

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSevenLeftCropSeam
open NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
open NeutralNineCap.EightBulkNineIntervalExactProfile
open NeutralNineCap.EightBulkRightAnchoredEighteenProfile
open NeutralNineCap.EightBulkRightAnchoredMarginTwoFourHeads
open NeutralNineCap.EightBulkFourHeadPrefixClockExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingResidualHeadEquations" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
    `NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.actual_head_equations))
macro "existingResidualSevenCell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
    `NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.phase_seven_cell))
macro "existingResidualSecondNotEighteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoHead.second_cell_not_eighteen))

private theorem scalar_eight_fibers
    (v t d y m a b : Nat)
    (_v0 : 3≤v) (_v1 : v≤18) (_t : t≤1)
    (_d : d=1 ∨ d=4 ∨ d=5 ∨ d=8)
    (_y0 : 1≤y) (_y1 : y≤9)
    (_y : y=v%10+(v+t)/10)
    (_m : m=(d+9*t+v/10)%10+(v+t)%10)
    (_m8 : m≤8) (_a : a=(y+1)%10+y%10)
    (_head : a=3 ∨ a=5 ∨ a=11 ∨ a=13)
    (_b : b=2*m) :
    y=v%9 ∧ m=d+y ∧ a=2*y+1 ∧
      ((a=3 ∧ b=4 ∧ d=1) ∨
       (a=3 ∧ b=10 ∧ d=4) ∨
       (a=3 ∧ b=12 ∧ d=5) ∨
       (a=5 ∧ b=6 ∧ d=1) ∨
       (a=5 ∧ b=12 ∧ d=4) ∨
       (a=5 ∧ b=14 ∧ d=5) ∨
       (a=11 ∧ b=12 ∧ d=1) ∨
       (a=13 ∧ b=14 ∧ d=1)) := by
  have ys : y=1 ∨ y=2 ∨ y=5 ∨ y=6 := by omega
  have v9 : v≠9 := by omega
  have tbit : t=0 ∨ t=1 := by omega
  have fiber : y=v%9 ∧ m=d+y := by
    by_cases small : v≤8
    · have q0 : (v+t)/10=0 := by omega
      have s0 : v/10=0 := by omega
      rcases _d with d1 | d4 | d5 | d8 <;>
        rcases tbit with t0 | t1 <;> omega
    · have ten : 10≤v := by omega
      have q1 : (v+t)/10=1 := by omega
      have s1 : v/10=1 := by omega
      rcases _d with d1 | d4 | d5 | d8 <;>
        rcases tbit with t0 | t1 <;> omega
  rcases _d with d1 | d4 | d5 | d8 <;>
    rcases ys with y1 | y2 | y5 | y6 <;> omega

private theorem phase_six_cell
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (j : Nat) (hj0 : 9≤j) (hj1 : j≤10) :
    cell (fullRow k R 7) j=
      (cell (fullRow k R 6) j+
        lowAt (fullRow k R 6) (rightFrameAt 6).lowIn j)%10+
      (cell (fullRow k R 6) (j-1)+
        highAt (fullRow k R 6) (rightFrameAt 6).highIn j)%10 := by
  have crop : (rightFrameAt 6).targetLeft.length=0 := rfl
  have parity : 6%2=0 := by decide
  have edge := right_cap_interior_step 6 j
    (fullRow k R 6) (fullRow k R 7) (existingSeamHeadEdge k R hk h 6)
    (by omega) (by rw [existingSeamHeadLength k R hk h]; omega)
    (by rw [crop]; omega)
    (by rw [crop,Nat.sub_zero,existingSeamHeadLength k R hk h]; omega)
  simpa only [cell,crop,Nat.sub_zero,parity,ite_true] using edge

theorem returning_margin_two_seam_prefix_fibers
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18) :
    ∃ d, 1≤d ∧ d≤8 ∧
      (if n%2=0 then d=1 ∨ d=4 else d=8 ∨ d=5) ∧
      cell (fullRow k R 6) 10%9=d ∧
      cell (fullRow k R 7) 9=cell (fullRow k R 6) 9%9 ∧
      cell (fullRow k R 7) 10=d+cell (fullRow k R 7) 9 ∧
      cell (fullRow k R 8) 8=2*cell (fullRow k R 7) 9+1 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 10=0 ∧
      ((cell (fullRow k R 8) 8=3 ∧ cell (fullRow k R 8) 9=4 ∧ d=1) ∨
       (cell (fullRow k R 8) 8=3 ∧ cell (fullRow k R 8) 9=10 ∧ d=4) ∨
       (cell (fullRow k R 8) 8=3 ∧ cell (fullRow k R 8) 9=12 ∧ d=5) ∨
       (cell (fullRow k R 8) 8=5 ∧ cell (fullRow k R 8) 9=6 ∧ d=1) ∨
       (cell (fullRow k R 8) 8=5 ∧ cell (fullRow k R 8) 9=12 ∧ d=4) ∨
       (cell (fullRow k R 8) 8=5 ∧ cell (fullRow k R 8) 9=14 ∧ d=5) ∨
       (cell (fullRow k R 8) 8=11 ∧ cell (fullRow k R 8) 9=12 ∧ d=1) ∨
       (cell (fullRow k R 8) 8=13 ∧ cell (fullRow k R 8) 9=14 ∧ d=1)) := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have hw : 8≤(R 0).length := by omega
  have clamp := returning_phase_six_zero_first_cap k R hk h (by omega)
  change A 6 8=0 ∧ A 7 8=10 ∧ H 7 9=0 at clamp
  have heads := returning_margin_two_first_cap_four_cases k R hk h n hn hanchor hrun
  change A 8 8=3 ∨ A 8 8=5 ∨ A 8 8=11 ∨ A 8 8=13 at heads
  have profile := returning_right_anchored_eighteen_interval_profile
    k R hk h 2 n hn hanchor hrun
  have nine : cell (fullRow k R 7) 11=9 := by
    simpa only [Nat.add_zero] using profile.1 0 (by omega)
  have exact_profile := returning_phase_eight_eighteen_interval_nine_exact_profile
    k R hk h 2 n hn (by omega) hrun nine
  have l711 : L 7 11=0 := exact_profile.1.2.1
  rcases profile.2 with ⟨d,hd0,hd8,parity,lift⟩
  have lifted := lift 0 (by omega)
  have sync : H 6 10=L 6 11 := lifted.1
  have coefficient : A 6 10=d+9*L 6 11 := by
    simpa only [Nat.add_zero,if_pos (show 0%2=0 by decide)] using lifted.2
  have cformula : A 6 10=d+9*H 6 10 := by omega
  have low_step (u j : Nat) (hj : j<8+(R 0).length) :
      L u (j+1)=(A u j+L u j)/10 :=
    existingSeamHeadLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have high_step (u j : Nat) (hj : j<8+(R 0).length) :
      H u j=(A u j+H u (j+1))/10 :=
    existingSeamHeadHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have bit (u j : Nat) : H u j≤1 :=
    existingSeamHeadHighBound (fullRow k R u)
      (existingSeamHeadEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingSeamHeadFrameHigh u)
  have vmin : 3≤A 6 9 := returning_phase_six_second_cap_lower_bound k R hk h (by omega)
  have vmax : A 6 9≤18 :=
    existingSeamHeadCellBound (fullRow k R 6)
      (existingSeamHeadEdge k R hk h 6).1 9
  have run10 : A 8 10=18 := by simpa only [Nat.add_zero] using hrun 0 (by omega)
  have run11 : A 8 11=18 := hrun 1 (by omega)
  have run12 : A 8 12=18 := hrun 2 (by omega)
  have second_ne : A 8 9≠18 :=
    existingResidualSecondNotEighteen k R hk h (by omega) run10 run11 run12
  have edge11 := existingResidualSevenCell k R hk h 11 (by omega) (by omega)
  rw [nine,l711,run10] at edge11
  have h712 : H 7 12=0 := by have bound := bit 7 12; omega
  have h711 : H 7 11=0 := by
    have step := high_step 7 11 (by omega)
    rw [nine,h712] at step
    exact step
  have low711 := low_step 7 10 (by omega)
  rw [l711] at low711
  have m9 : A 7 10≤9 := by omega
  have h710 : H 7 10=0 := by
    have step := high_step 7 10 (by omega)
    rw [h711] at step
    omega
  have head_equations := existingResidualHeadEquations k R hk h (by omega)
  rcases head_equations with ⟨ypos,yle,_yh,head_eq⟩
  change 1≤A 7 9 at ypos
  change A 7 9≤9 at yle
  change A 8 8=(A 7 9+1)%10+(A 7 9+H 7 10)%10 at head_eq
  rw [h710,Nat.add_zero] at head_eq
  have ys : A 7 9=1 ∨ A 7 9=2 ∨ A 7 9=5 ∨ A 7 9=6 := by omega
  have low78 : L 7 8=0 := rfl
  have l79 : L 7 9=1 := by
    have step := low_step 7 8 (by omega)
    rw [clamp.2.1,low78] at step
    exact step
  have l710 : L 7 10=0 := by
    have step := low_step 7 9 (by omega)
    rw [l79] at step
    omega
  have bedge := existingResidualSevenCell k R hk h 10 (by omega) (by omega)
  change A 8 9=(A 7 10+L 7 10)%10+(A 7 10+H 7 11)%10 at bedge
  rw [l710,h711,Nat.add_zero] at bedge
  have bform : A 8 9=2*A 7 10 := by omega
  have m8 : A 7 10≤8 := by omega
  have ports6 := returning_phase_two_six_left_ports k R hk h 6 (by decide) (by decide)
  have l68 : L 6 8=1 := ports6.1
  have l69 : L 6 9=0 := by
    have step := low_step 6 8 (by omega)
    rw [l68,clamp.1] at step
    exact step
  have l610 : L 6 10=A 6 9/10 := by
    have step := low_step 6 9 (by omega)
    simpa only [l69,Nat.add_zero] using step
  have h69 := high_step 6 9 (by omega)
  have qsmall : H 6 9<10 := by have bound := bit 6 9; omega
  have yedge := phase_six_cell k R hk h (by omega) 9 (by decide) (by decide)
  change A 7 9=(A 6 9+L 6 9)%10+(A 6 8+H 6 9)%10 at yedge
  rw [l69,clamp.1,Nat.add_zero,Nat.zero_add,Nat.mod_eq_of_lt qsmall] at yedge
  have yform : A 7 9=A 6 9%10+(A 6 9+H 6 10)/10 := by omega
  have medge := phase_six_cell k R hk h (by omega) 10 (by decide) (by decide)
  change A 7 10=(A 6 10+L 6 10)%10+(A 6 9+H 6 10)%10 at medge
  rw [cformula,l610] at medge
  have dcases : d=1 ∨ d=4 ∨ d=5 ∨ d=8 := by
    by_cases even : n%2=0
    · rw [if_pos even] at parity
      omega
    · rw [if_neg even] at parity
      omega
  have normal := scalar_eight_fibers (A 6 9) (H 6 10) d
    (A 7 9) (A 7 10) (A 8 8) (A 8 9)
    vmin vmax (bit 6 10) dcases ypos yle yform medge m8 head_eq heads bform
  have residue : A 6 10%9=d := by omega
  exact ⟨d,hd0,hd8,parity,residue,normal.1,normal.2.1,
    normal.2.2.1,l710,normal.2.2.2⟩

theorem returning_margin_two_seam_remaining_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18) :
    cell (fullRow k R 8) 8=5 ∧ cell (fullRow k R 8) 9=14 ∧
      n%2=1 ∧ cell (fullRow k R 6) 10%9=5 ∧
      cell (fullRow k R 6) 9=11 ∧
      cell (fullRow k R 7) 9=2 ∧ cell (fullRow k R 7) 10=7 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 10=0 := by
  rcases returning_margin_two_seam_prefix_fibers k R hk h n hn hanchor hrun with
    ⟨d,_hd0,_hd8,parity,residue,yform,mform,aform,l710,fibers⟩
  have first : cell (fullRow k R 8) 10=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  have second : cell (fullRow k R 8) 11=18 := hrun 1 (by omega)
  have remaining : cell (fullRow k R 8) 8=5 ∧
      cell (fullRow k R 8) 9=14 ∧ d=5 := by
    by_contra bad_remaining
    have bad_prefix :
        (cell (fullRow k R 8) 8=3 ∧
          (cell (fullRow k R 8) 9=4 ∨ cell (fullRow k R 8) 9=10 ∨
           cell (fullRow k R 8) 9=12)) ∨
        (cell (fullRow k R 8) 8=5 ∧
          (cell (fullRow k R 8) 9=6 ∨ cell (fullRow k R 8) 9=12)) ∨
        (cell (fullRow k R 8) 8=11 ∧ cell (fullRow k R 8) 9=12) ∨
        (cell (fullRow k R 8) 8=13 ∧ cell (fullRow k R 8) 9=14) := by omega
    exact returning_phase_eight_seven_prefix_classes_impossible
      k R hk h (by omega) bad_prefix first second
  have odd : n%2=1 := by
    by_cases even : n%2=0
    · rw [if_pos even] at parity
      omega
    · have bound : n%2<2 := Nat.mod_lt _ (by decide)
      omega
  have ymin : 3≤cell (fullRow k R 6) 9 :=
    returning_phase_six_second_cap_lower_bound k R hk h (by omega)
  have ymax : cell (fullRow k R 6) 9≤18 :=
    existingSeamHeadCellBound (fullRow k R 6)
      (existingSeamHeadEdge k R hk h 6).1 9
  refine ⟨remaining.1,remaining.2.1,odd,?_,?_,?_,?_,l710⟩ <;> omega

theorem returning_right_anchored_seam_remaining_cases
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    3≤r ∨ (r=2 ∧ n%2=1 ∧
      cell (fullRow k R 8) 8=5 ∧ cell (fullRow k R 8) 9=14) := by
  have partition := returning_right_anchored_eighteen_four_head_cases
    k R hk h r n hn hanchor hrun
  rcases partition with large | ⟨two,_heads⟩
  · exact Or.inl large
  · subst r
    have profile := returning_margin_two_seam_remaining_profile
      k R hk h n hn hanchor hrun
    exact Or.inr ⟨rfl,profile.2.2.1,profile.1,profile.2.1⟩

#print axioms returning_margin_two_seam_prefix_fibers
#print axioms returning_margin_two_seam_remaining_profile
#print axioms returning_right_anchored_seam_remaining_cases
end NeutralNineCap.EightBulkMarginTwoSeamResidualProfile
