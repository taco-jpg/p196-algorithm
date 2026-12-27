import P196.NeutralNineCap.EightBulkMarginThreeSeamPorts
import P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile

/-!
SOURCE ONLY, UNCOMPILED.
A small even first phase-eight coefficient fixes the actual reverse scan
at raw ten to one. The SAME phase-six edges and the positive right-entry
lift force the intervening phase-seven coefficient below ten, whereas
its reverse recurrence forces it at least ten. The local endpoint keeps
the actual lift explicit; the interval endpoint obtains it from the
same returning history. Width five permits current raw twelve and the
successor scan thirteen, which may be terminal. No interval occurrence,
independent carry assignment, or realized abstract path is supplied.
-/
namespace NeutralNineCap.EightBulkMarginThreeSmallEvenHeads

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSevenLeftCropSeam
open NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions
open NeutralNineCap.EightBulkMarginThreeSeamPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem small_second_output_predecessor (v t y : Nat)
    (hv0 : 3≤v) (hv1 : v≤18) (ht : t≤1)
    (_hy0 : 1≤y) (hy1 : y≤2)
    (heq : y=v%10+(v+t)/10) : v=y+9 := by
  by_cases small : v<10
  · rw [Nat.mod_eq_of_lt small] at heq
    omega
  · have quotient : (v+t)/10=1 := by omega
    rw [quotient] at heq
    omega

private theorem small_head_residue_balance (z t d y x m : Nat)
    (hz : z≤18) (ht : t≤1)
    (hd0 : 1≤d) (hd1 : d≤8) (hy0 : 1≤y) (_hy1 : y≤2)
    (hm : m≤8)
    (hx : x=(z+1)%10+(y-1)+(z+t)/10)
    (heq : m=(d+9*t+(z+1)/10)%10+(z+t)%10) :
    m+y=d+x := by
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

/-- A local actual-row obstruction. The positive phase-six lift and the
phase-seven nine entry are explicit premises on the SAME return. -/
theorem returning_small_even_head_of_actual_positive_entry_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hnine : cell (fullRow k R 7) 12=9)
    (hnext : cell (fullRow k R 8) 11=18)
    (d : Nat) (hd0 : 1≤d) (hd1 : d≤8)
    (hlift : cell (fullRow k R 6) 11=
      d+9*highAt (fullRow k R 6) (rightFrameAt 6).highIn 11)
    (ha : cell (fullRow k R 8) 8=4 ∨
      cell (fullRow k R 8) 8=6) : False := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have ports := returning_phase_eight_three_cell_correlated_ports
    k R hk h hw hnine hnext
  change 1≤A 7 9 ∧ A 7 9≤8 ∧ H 7 10≤1 ∧ L 7 10=0 ∧
    H 7 11=0 ∧ L 7 11=H 7 10 ∧ A 7 11+H 7 10≤9 ∧
    A 8 8=2*A 7 9+1+H 7 10 ∧
    A 8 9=2*(A 7 10%10) ∧ A 8 10=2*A 7 11+H 7 10 at ports
  rcases ports with
    ⟨ypos,_ymax,qbit,_low10,high11,_sync,cut_bound,head,_second,_third⟩
  change A 8 8=4 ∨ A 8 8=6 at ha
  have small_head : 1≤A 7 9 ∧ A 7 9≤2 ∧ H 7 10=1 := by omega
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
  have xlarge : 10≤A 7 10 := by
    have step := high_step 7 10 (by omega)
    change H 7 10=(A 7 10+H 7 11)/10 at step
    rw [small_head.2.2,high11,Nat.add_zero] at step
    omega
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
  have left_ports := returning_phase_two_six_left_ports
    k R hk h 6 (by decide) (by decide)
  have l69 : L 6 9=0 := by
    have step := low_step 6 8 (by omega)
    change L 6 9=(A 6 8+L 6 8)/10 at step
    rw [left_ports.1] at step
    change L 6 9=(A 6 8+1)/10 at step
    rw [clamp.1] at step
    exact step
  have first_edge := even6 9 (by decide) (by decide)
  change A 7 9=(A 6 9+L 6 9)%10+(A 6 8+H 6 9)%10 at first_edge
  rw [l69,clamp.1,Nat.add_zero,Nat.zero_add] at first_edge
  have bit69 := high_bit 6 9
  have small69 : H 6 9<10 := by omega
  have high69 := high_step 6 9 (by omega)
  change H 6 9=(A 6 9+H 6 10)/10 at high69
  rw [Nat.mod_eq_of_lt small69,high69] at first_edge
  have vmin : 3≤A 6 9 :=
    returning_phase_six_second_cap_lower_bound k R hk h (by omega)
  have vmax : A 6 9≤18 :=
    existingSeamHeadCellBound (fullRow k R 6)
      (existingSeamHeadEdge k R hk h 6).1 9
  have vform : A 6 9=A 7 9+9 :=
    small_second_output_predecessor (A 6 9) (H 6 10) (A 7 9)
      vmin vmax (high_bit 6 10) small_head.1 small_head.2.1 first_edge
  have l610 : L 6 10=1 := by
    have step := low_step 6 9 (by omega)
    change L 6 10=(A 6 9+L 6 9)/10 at step
    rw [vform,l69] at step
    omega
  have l611 : L 6 11=(A 6 10+1)/10 := by
    have step := low_step 6 10 (by omega)
    change L 6 11=(A 6 10+L 6 10)/10 at step
    rw [l610] at step
    exact step
  have xedge := even6 10 (by decide) (by decide)
  change A 7 10=(A 6 10+L 6 10)%10+(A 6 9+H 6 10)%10 at xedge
  rw [l610,vform] at xedge
  have digit : (A 7 9+9+H 6 10)%10=A 7 9-1+H 6 10 := by
    have bit := high_bit 6 10
    omega
  have high610 := high_step 6 10 (by omega)
  change H 6 10=(A 6 10+H 6 11)/10 at high610
  rw [digit,high610] at xedge
  have xform :
      A 7 10=(A 6 10+1)%10+(A 7 9-1)+(A 6 10+H 6 11)/10 := by omega
  have medge := even6 11 (by decide) (by decide)
  change A 7 11=(A 6 11+L 6 11)%10+(A 6 10+H 6 11)%10 at medge
  change A 6 11=d+9*H 6 11 at hlift
  rw [hlift,l611] at medge
  have zbound : A 6 10≤18 :=
    existingSeamHeadCellBound (fullRow k R 6)
      (existingSeamHeadEdge k R hk h 6).1 10
  have balance := small_head_residue_balance
    (A 6 10) (H 6 11) d (A 7 9) (A 7 10) (A 7 11)
    zbound (high_bit 6 11) hd0 hd1 small_head.1 small_head.2.1 m8 xform medge
  omega

/-- Both interval parities are covered. The supplied interval stays on
the same complete return; the theorem does not assert its occurrence. -/
theorem returning_margin_three_small_even_head_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 3+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18)
    (ha : cell (fullRow k R 8) 8=4 ∨
      cell (fullRow k R 8) 8=6) : False := by
  have profile :=
    EightBulkRightAnchoredEighteenProfile.returning_right_anchored_eighteen_interval_profile
      k R hk h 3 n hn hanchor hrun
  have entry : cell (fullRow k R 7) 12=9 := by
    simpa only [Nat.add_zero] using profile.1 0 (by omega)
  have output : cell (fullRow k R 8) 11=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  rcases profile.2 with ⟨d,hd0,hd1,_parity,lift⟩
  have at_zero := lift 0 (by omega)
  change
    highAt (fullRow k R 6) (rightFrameAt 6).highIn 11=
      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn 12 ∧
    cell (fullRow k R 6) 11=
      d+9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn 12 at at_zero
  have value6 : cell (fullRow k R 6) 11=
      d+9*highAt (fullRow k R 6) (rightFrameAt 6).highIn 11 := by
    rw [at_zero.1]
    exact at_zero.2
  exact returning_small_even_head_of_actual_positive_entry_impossible
    k R hk h (by omega) entry output d hd0 hd1 value6 ha

#print axioms returning_small_even_head_of_actual_positive_entry_impossible
#print axioms returning_margin_three_small_even_head_impossible
end NeutralNineCap.EightBulkMarginThreeSmallEvenHeads
