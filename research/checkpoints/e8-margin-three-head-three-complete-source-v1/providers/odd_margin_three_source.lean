import P196.NeutralNineCap.EightBulkHeadThreeOddMarginPrefixes
import P196.NeutralNineCap.EightBulkRightAnchoredMarginThreeParity
import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoSeamExclusion

/-!
SOURCE ONLY, UNCOMPILED.
The supplied right-anchored interval starts at cap index three.
For first coefficient three, the same low/high recurrences expose
the actual preceding phase-seven coefficient and the actual phase-six
residue parameter. The odd-length alternatives reduce to five prefixes
excluded by the preceding actual-clock source.
No interval occurrence, exterior bit, or returning cap is selected.
-/
namespace NeutralNineCap.EightBulkMarginThreeHeadThree

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSevenLeftCropSeam
open NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
open NeutralNineCap.EightBulkMarginThreeSeamPorts
open NeutralNineCap.EightBulkHeadThreeOddMarginPrefixes
open NeutralNineCap.EightBulkRightAnchoredMarginTwoSeamExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem second_from_unit_output (v t : Nat)
    (hv0 : 3≤v) (hv1 : v≤18) (ht : t≤1)
    (heq : 1=v%10+(v+t)/10) : v=10 := by
  by_cases small : v<10
  · rw [Nat.mod_eq_of_lt small] at heq
    omega
  · have quotient : (v+t)/10=1 := by omega
    rw [quotient] at heq
    omega

private theorem head_three_residue_relation (z t d x m : Nat)
    (hz : z≤18) (ht : t≤1) (hd0 : 1≤d) (hd1 : d≤8)
    (hm : m≤8)
    (hx : x=(z+1)%10+(z+t)/10)
    (heq : m=(d+9*t+(z+1)/10)%10+(z+t)%10) :
    1≤x ∧ m+1=d+x := by
  by_cases small : z≤8
  · have quotient : (z+t)/10=0 := by omega
    have low_quotient : (z+1)/10=0 := by omega
    rw [quotient] at hx
    rw [low_quotient] at heq
    have bits : t=0 ∨ t=1 := by omega
    rcases bits with rfl | rfl <;> omega
  · by_cases nine : z=9
    · subst z
      have bits : t=0 ∨ t=1 := by omega
      rcases bits with rfl | rfl <;> omega
    · have quotient : (z+t)/10=1 := by omega
      have low_quotient : (z+1)/10=1 := by omega
      rw [quotient] at hx
      rw [low_quotient] at heq
      have bits : t=0 ∨ t=1 := by omega
      rcases bits with rfl | rfl <;> omega

private theorem preceding_cell_not_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 3+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18) :
    cell (fullRow k R 8) 10≠18 := by
  intro previous
  have longer : ∀ i, i<n+1 → cell (fullRow k R 8) (8+2+i)=18 := by
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero] using previous
    | succ j =>
      have bound : j<n := by omega
      have index : 8+2+(j+1)=8+3+j := by omega
      rw [index]
      exact hrun j bound
  exact returning_margin_two_eighteen_interval_impossible
    k R hk h (n+1) (by omega) (by omega) longer

theorem returning_margin_three_head_three_correlated_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 3+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18)
    (ha : cell (fullRow k R 8) 8=3) :
    ∃ d, 1≤d ∧ d≤8 ∧
      (if n%2=0 then d=1 ∨ d=4 else d=8 ∨ d=5) ∧
      1≤cell (fullRow k R 7) 10 ∧
      d+cell (fullRow k R 7) 10≤9 ∧
      cell (fullRow k R 6) 9=10 ∧
      cell (fullRow k R 7) 9=1 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn 10=0 ∧
      cell (fullRow k R 8) 9=2*cell (fullRow k R 7) 10 ∧
      cell (fullRow k R 8) 10=2*(d+cell (fullRow k R 7) 10-1) := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have width : 9≤(R 0).length := by omega
  have profile :=
    EightBulkRightAnchoredEighteenProfile.returning_right_anchored_eighteen_interval_profile
      k R hk h 3 n hn hanchor hrun
  have entry : A 7 12=9 := by
    simpa only [Nat.add_zero] using profile.1 0 (by omega)
  have output : A 8 11=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  have ports := returning_phase_eight_three_cell_correlated_ports
    k R hk h (by omega) entry output
  change 1≤A 7 9 ∧ A 7 9≤8 ∧ H 7 10≤1 ∧ L 7 10=0 ∧ H 7 11=0 ∧
    L 7 11=H 7 10 ∧ A 7 11+H 7 10≤9 ∧
    A 8 8=2*A 7 9+1+H 7 10 ∧
    A 8 9=2*(A 7 10%10) ∧ A 8 10=2*A 7 11+H 7 10 at ports
  rcases ports with ⟨ypos,_ymax,_qbit,_low10,_high11,_sync,cut_bound,head,second,third⟩
  change A 8 8=3 at ha
  have yq : A 7 9=1 ∧ H 7 10=0 := by omega
  have not_previous := preceding_cell_not_eighteen k R hk h n hn hanchor hrun
  change A 8 10≠18 at not_previous
  have m8 : A 7 11≤8 := by omega
  have low_step (u j : Nat) (hj : j<8+(R 0).length) :
      L u (j+1)=(A u j+L u j)/10 :=
    existingSeamHeadLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have high_step (u j : Nat) (hj : j<8+(R 0).length) :
      H u j=(A u j+H u (j+1))/10 :=
    existingSeamHeadHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [existingSeamHeadLength k R hk h]; exact hj)
  have high_bit (u j : Nat) : H u j≤1 :=
    existingSeamHeadHighBound (fullRow k R u)
      (existingSeamHeadEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingSeamHeadFrameHigh u)
  have even6 (j : Nat) (hj0 : 9≤j) (hj1 : j≤11) :
      A 7 j=(A 6 j+L 6 j)%10+(A 6 (j-1)+H 6 j)%10 := by
    have crop : (rightFrameAt 6).targetLeft.length=0 := rfl
    have even : 6%2=0 := by decide
    have edge := right_cap_interior_step 6 j
      (fullRow k R 6) (fullRow k R 7) (existingSeamHeadEdge k R hk h 6)
      (by omega) (by rw [existingSeamHeadLength k R hk h]; omega)
      (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,existingSeamHeadLength k R hk h]; omega)
    simpa only [cell,crop,Nat.sub_zero,even,ite_true] using edge
  have clamp := returning_phase_six_zero_first_cap k R hk h (by omega)
  change A 6 8=0 ∧ A 7 8=10 ∧ H 7 9=0 at clamp
  have left_ports := returning_phase_two_six_left_ports k R hk h 6 (by decide) (by decide)
  have l69 : L 6 9=0 := by
    have step := low_step 6 8 (by omega)
    rw [left_ports.1] at step
    change L 6 9=(A 6 8+1)/10 at step
    rw [clamp.1] at step
    exact step
  have first_edge := even6 9 (by decide) (by decide)
  change A 7 9=(A 6 9+L 6 9)%10+(A 6 8+H 6 9)%10 at first_edge
  rw [l69,clamp.1,Nat.add_zero,Nat.zero_add] at first_edge
  have bit69 := high_bit 6 9
  have small69 : H 6 9<10 := by omega
  rw [Nat.mod_eq_of_lt small69,yq.1,high_step 6 9 (by omega)] at first_edge
  have vmin : 3≤A 6 9 := returning_phase_six_second_cap_lower_bound k R hk h (by omega)
  have vmax : A 6 9≤18 :=
    existingSeamHeadCellBound (fullRow k R 6) (existingSeamHeadEdge k R hk h 6).1 9
  have v10 : A 6 9=10 :=
    second_from_unit_output (A 6 9) (H 6 10) vmin vmax (high_bit 6 10) first_edge
  have l610 : L 6 10=1 := by
    have step := low_step 6 9 (by omega)
    rw [v10,l69] at step
    exact step
  have l611 : L 6 11=(A 6 10+1)/10 := by
    have step := low_step 6 10 (by omega)
    rw [l610] at step
    exact step
  rcases profile.2 with ⟨d,hd0,hd1,parity,lift⟩
  have at_zero := lift 0 (by omega)
  change H 6 11=L 6 12 ∧ A 6 11=d+9*L 6 12 at at_zero
  have value6 : A 6 11=d+9*H 6 11 := by
    rw [at_zero.1]
    exact at_zero.2
  have xedge := even6 10 (by decide) (by decide)
  change A 7 10=(A 6 10+L 6 10)%10+(A 6 9+H 6 10)%10 at xedge
  rw [l610,v10] at xedge
  have digit : (10+H 6 10)%10=H 6 10 := by
    have bit := high_bit 6 10
    omega
  rw [digit,high_step 6 10 (by omega)] at xedge
  have medge := even6 11 (by decide) (by decide)
  change A 7 11=(A 6 11+L 6 11)%10+(A 6 10+H 6 11)%10 at medge
  rw [value6,l611] at medge
  have zbound : A 6 10≤18 :=
    existingSeamHeadCellBound (fullRow k R 6) (existingSeamHeadEdge k R hk h 6).1 10
  have relation := head_three_residue_relation (A 6 10) (H 6 11) d (A 7 10) (A 7 11)
    zbound (high_bit 6 11) hd0 hd1 m8 xedge medge
  have xsmall : A 7 10<10 := by omega
  rw [Nat.mod_eq_of_lt xsmall] at second
  have mform : A 7 11=d+A 7 10-1 := by omega
  rw [yq.2,Nat.add_zero,mform] at third
  exact ⟨d,hd0,hd1,parity,relation.1,by omega,v10,yq.1,yq.2,second,third⟩

theorem returning_odd_margin_three_head_three_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 3+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18)
    (hodd : n%2=1)
    (ha : cell (fullRow k R 8) 8=3) : False := by
  rcases returning_margin_three_head_three_correlated_prefix
    k R hk h n hn hanchor hrun ha with
    ⟨d,_hd0,_hd1,parity,xpos,limit,_v10,_y1,_q0,second,third⟩
  have odd : ¬n%2=0 := by omega
  simp only [odd,ite_false] at parity
  have output : cell (fullRow k R 8) 11=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  have prefixes :
      (cell (fullRow k R 8) 9=2 ∧
        (cell (fullRow k R 8) 10=10 ∨ cell (fullRow k R 8) 10=16)) ∨
      (cell (fullRow k R 8) 9=4 ∧ cell (fullRow k R 8) 10=12) ∨
      (cell (fullRow k R 8) 9=6 ∧ cell (fullRow k R 8) 10=14) ∨
      (cell (fullRow k R 8) 9=8 ∧ cell (fullRow k R 8) 10=16) := by
    rcases parity with eight | five
    · have xone : cell (fullRow k R 7) 10=1 := by omega
      exact Or.inl ⟨by omega,Or.inr (by omega)⟩
    · have cases : cell (fullRow k R 7) 10=1 ∨ cell (fullRow k R 7) 10=2 ∨
        cell (fullRow k R 7) 10=3 ∨ cell (fullRow k R 7) 10=4 := by omega
      rcases cases with one | two | three | four
      · exact Or.inl ⟨by omega,Or.inl (by omega)⟩
      · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))
  exact returning_head_three_odd_margin_prefixes_impossible
    k R hk h (by omega) ha prefixes output

#print axioms returning_margin_three_head_three_correlated_prefix
#print axioms returning_odd_margin_three_head_three_impossible
end NeutralNineCap.EightBulkMarginThreeHeadThree
