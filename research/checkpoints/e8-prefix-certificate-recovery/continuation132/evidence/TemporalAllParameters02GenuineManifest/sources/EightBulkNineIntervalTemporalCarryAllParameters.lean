import P196.NeutralNineCap.EightBulkNineIntervalTemporalCarry
import P196.NeutralNineCap.EightBulkNineIntervalExceptionalPredecessor

/-!
SOURCE ONLY, UNCOMPILED.

This separate composition retains the full exact-profile parameter range
0 <= d <= 9. Synchronization is asserted only at strict interior cells.
The stride charge nevertheless keeps its full endpoint range because its
cancellations occur only at intervening strict interior indices.

The endpoint terms remain the actual SAME-row phase-five scans. No fixed
port value, equality of arbitrary endpoint scans, interval occurrence,
spatial periodicity, or global return exclusion is inferred. Both direct
providers remain explicit pending source dependencies. The older temporal
module and its concrete two-edge ambiguity theorem remain unchanged.
-/
namespace NeutralNineCap.EightBulkNineIntervalTemporalCarryAllParameters

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkOddEighteenPredecessor
open NeutralNineCap.EightBulkNineIntervalExactProfile
open NeutralNineCap.EightBulkNineIntervalTemporalCarry
open NeutralNineCap.EightBulkNineIntervalExceptionalPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingTemporalNonNineExitSync" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineIntervalTemporalCarry
    `NeutralNineCap.EightBulkNineIntervalTemporalCarry.odd_non_nine_exit_sync))
macro "existingTemporalOddLiftParity" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineIntervalTemporalCarry
    `NeutralNineCap.EightBulkNineIntervalTemporalCarry.odd_lift_parity))
macro "existingTemporalAlternatingParity" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineIntervalTemporalCarry
    `NeutralNineCap.EightBulkNineIntervalTemporalCarry.alternating_parity))

private theorem stride_boundary_parity_of_interior_sync
    (L H C : Nat → Nat) (d n : Nat)
    (sync : ∀ i, 0<i → i<n → H i=L (i+1))
    (parity : ∀ i, i<=n → (C i+L i+H (i+1))%2=(d+i)%2) :
    ∀ j m, j+2*m<=n →
      strideLiftSum C j (m+1)%2=
        (L j+H (j+2*m+1)+(m+1)*(d+j))%2 := by
  intro j m
  induction m with
  | zero =>
      intro hj
      have first := parity j (by omega)
      simp only [strideLiftSum,Nat.mul_zero,Nat.add_zero,
        Nat.zero_add,Nat.zero_mul,Nat.one_mul]
      omega
  | succ m ih =>
      intro hm
      have previous := ih (by omega)
      have next := parity (j+2*(m+1)) (by omega)
      have join := sync (j+2*m+1) (by omega) (by omega)
      have join_index : j+2*m+1+1=j+2*(m+1) := by omega
      rw [join_index] at join
      have unfold_sum :
          strideLiftSum C j ((m+1)+1)=
            strideLiftSum C j (m+1)+C (j+2*(m+1)) := rfl
      have product :
          ((m+1)+1)*(d+j)=(m+1)*(d+j)+(d+j) := by
        rw [Nat.add_mul,Nat.one_mul]
      change strideLiftSum C j ((m+1)+1)%2=
        (L j+H (j+2*(m+1)+1)+((m+1)+1)*(d+j))%2
      rw [unfold_sum,product]
      omega

/-- One actual incoming edge supplies the row equation, all low-bit
bounds, and non-nine synchronization. No normalized parameter is needed. -/
private theorem actual_phase_five_profile_edge
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hmargin : r+n<(R 0).length) :
    (∀ i, i<=n →
      cell (fullRow k R 6) (8+r+i)=
        (cell (fullRow k R 5) (8+r+i)+phaseFiveLow k R r i)%10+
        (cell (fullRow k R 5) (8+r+i)+phaseFiveHigh k R r (i+1))%10) ∧
    (∀ i, phaseFiveLow k R r i<=1) ∧
    (∀ i, i<=n → cell (fullRow k R 6) (8+r+i)≠9 →
      phaseFiveHigh k R r i=phaseFiveLow k R r (i+1)) := by
  have edge5 : Accept (rightFrameAt 5) (fullRow k R 5) (fullRow k R 6) :=
    existingEighteenEdge k R hk h 5
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw : (word u).length=8 := (existingEighteenPorts u).1
    have hr := existingEighteenWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  have row : ∀ i, i<=n →
      cell (fullRow k R 6) (8+r+i)=
        (cell (fullRow k R 5) (8+r+i)+phaseFiveLow k R r i)%10+
        (cell (fullRow k R 5) (8+r+i)+phaseFiveHigh k R r (i+1))%10 := by
    intro i hi
    have crop : (rightFrameAt 5).targetLeft.length=0 := rfl
    have result := right_cap_interior_step 5 (8+r+i)
      (fullRow k R 5) (fullRow k R 6) edge5 (by omega)
      (by rw [hlen] <;> omega) (by rw [crop] <;> omega)
      (by rw [crop,Nat.sub_zero,hlen] <;> omega)
    rw [if_neg (show ¬5%2=0 from by decide)] at result
    simpa only [crop,Nat.sub_zero,cell,phaseFiveLow,phaseFiveHigh,
      Nat.add_assoc] using result
  have low_bound : ∀ i, phaseFiveLow k R r i<=1 := by
    intro i
    exact existingEighteenLowBound _ edge5.1 _ _ (low_in_le 5)
  have high_bound : ∀ i, phaseFiveHigh k R r i<=1 := by
    intro i
    exact existingEighteenHighBound _ edge5.1 _ _
      (existingEighteenFrameHigh 5)
  refine ⟨row,low_bound,?_⟩
  intro i hi not_nine
  have ab := existingEighteenCellBound _ edge5.1 (8+r+i)
  have source_index : 8+r+i<(fullRow k R 5).length := by
    rw [hlen 5]
    simpa only [Nat.add_assoc] using
      Nat.add_lt_add_left
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi r) hmargin) 8
  have lo : phaseFiveLow k R r (i+1)=
      (cell (fullRow k R 5) (8+r+i)+phaseFiveLow k R r i)/10 := by
    have result := existingEighteenLowSucc (fullRow k R 5) (rightFrameAt 5).lowIn
      (8+r+i) source_index
    simpa only [phaseFiveLow,Nat.add_assoc] using result
  have rev : phaseFiveHigh k R r i=
      (cell (fullRow k R 5) (8+r+i)+phaseFiveHigh k R r (i+1))/10 := by
    have result := existingEighteenHighSucc (fullRow k R 5) (rightFrameAt 5).highIn
      (8+r+i) source_index
    simpa only [phaseFiveHigh,Nat.add_assoc] using result
  exact (existingTemporalNonNineExitSync _ _ _ _ _ _
    ab (low_bound i) (high_bound (i+1)) lo rev (row i hi) not_nine).symm

/-- Every strict interior profile cell has coincident actual phase-five
exits. The exceptional-nine provider is used exactly when the target
coefficient is nine; the ordinary scalar result handles all other values. -/
theorem returning_nine_interval_phase_five_interior_exit_sync
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hnine : cell (fullRow k R 7) (8+r+1)=9) :
    ∀ i, 0<i → i<n →
      phaseFiveHigh k R r i=phaseFiveLow k R r (i+1) := by
  have ordinary := (actual_phase_five_profile_edge
    k R hk h r n hmargin).2.2
  intro i positive inside
  by_cases nine : cell (fullRow k R 6) (8+r+i)=9
  · have result := (returning_phase_six_interior_nine_phase_five_sync
      k R hk h r n hn hmargin hrun hnine i positive inside nine).1
    simpa only [phaseFiveHigh,phaseFiveLow,Nat.add_assoc] using result
  · exact ordinary i (by omega) nine

/-- All normalized parameters d <= 9 satisfy the full-range stride
charge. Synchronization is only asserted strictly inside the interval.
The recurrence consequently stops before it would require endpoint
synchronization. Both physical endpoint scans remain in the charge. -/
theorem returning_nine_interval_all_parameter_temporal_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hnine : cell (fullRow k R 7) (8+r+1)=9) :
    ∃ d, d<=9 ∧
      (∀ i, i<=n →
        cell (fullRow k R 6) (8+r+i)=
          (if i%2=0 then d else 9-d)+9*phaseSixCarry k R r i) ∧
      (∀ i, 0<i → i<n →
        phaseFiveHigh k R r i=phaseFiveLow k R r (i+1)) ∧
      (∀ i, i+1<n →
        phaseFiveLow k R r (i+2)=
          (phaseFiveLow k R r i+d+i+phaseSixCarry k R r i)%2) ∧
      (∀ j m, j+2*m<=n →
        strideLiftSum (phaseSixCarry k R r) j (m+1)%2=
          (phaseFiveLow k R r j+
            phaseFiveHigh k R r (j+2*m+1)+(m+1)*(d+j))%2) := by
  obtain ⟨_outside,d,hd,profile⟩ :=
    returning_phase_eight_eighteen_interval_nine_exact_profile
      k R hk h r n hn hmargin hrun hnine
  have coefficients : ∀ i, i<=n →
      cell (fullRow k R 6) (8+r+i)=
        (if i%2=0 then d else 9-d)+9*phaseSixCarry k R r i := by
    intro i hi
    exact (profile i hi).2.1
  have actual := actual_phase_five_profile_edge k R hk h r n hmargin
  have sync := returning_nine_interval_phase_five_interior_exit_sync
    k R hk h r n hn hmargin hrun hnine
  have parity : ∀ i, i<=n →
      (phaseSixCarry k R r i+phaseFiveLow k R r i+
        phaseFiveHigh k R r (i+1))%2=(d+i)%2 := by
    intro i hi
    have output := actual.1 i hi
    have coefficient := coefficients i hi
    have local_parity := existingTemporalOddLiftParity
      (cell (fullRow k R 5) (8+r+i))
      (phaseFiveLow k R r i) (phaseFiveHigh k R r (i+1))
      (if i%2=0 then d else 9-d) (phaseSixCarry k R r i)
      (coefficient.symm.trans output)
    have alternating := existingTemporalAlternatingParity d i hd
    omega
  have two_step : ∀ i, i+1<n →
      phaseFiveLow k R r (i+2)=
        (phaseFiveLow k R r i+d+i+phaseSixCarry k R r i)%2 := by
    intro i hi
    have equation := parity i (by omega)
    have matching := sync (i+1) (by omega) hi
    have index : i+1+1=i+2 := by omega
    rw [index] at matching
    have bit := actual.2.1 (i+2)
    omega
  exact ⟨d,hd,coefficients,sync,two_step,
    stride_boundary_parity_of_interior_sync
      (phaseFiveLow k R r) (phaseFiveHigh k R r)
      (phaseSixCarry k R r) d n sync parity⟩

/-- Equal SAME-row endpoint scan values impose a parity restriction for
every normalized parameter, including zero and nine. This theorem keeps
the equality as an explicit extra physical premise. -/
theorem returning_nine_interval_all_parameter_equal_ports_lift_parity
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hnine : cell (fullRow k R 7) (8+r+1)=9)
    (j m : Nat) (hspan : j+2*m<=n)
    (hports :
      lowAt (fullRow k R 5) (rightFrameAt 5).lowIn (8+r+j)=
      highAt (fullRow k R 5) (rightFrameAt 5).highIn (8+r+(j+2*m+1))) :
    ∃ d, d<=9 ∧
      (∀ i, i<=n →
        cell (fullRow k R 6) (8+r+i)=
          (if i%2=0 then d else 9-d)+9*phaseSixCarry k R r i) ∧
      strideLiftSum (phaseSixCarry k R r) j (m+1)%2=
        ((m+1)*(d+j))%2 := by
  obtain ⟨d,hd,profile,_sync,_recurrence,charge⟩ :=
    returning_nine_interval_all_parameter_temporal_profile
      k R hk h r n hn hmargin hrun hnine
  have identity := charge j m hspan
  change phaseFiveLow k R r j=
    phaseFiveHigh k R r (j+2*m+1) at hports
  refine ⟨d,hd,profile,?_⟩
  omega

#print axioms returning_nine_interval_phase_five_interior_exit_sync
#print axioms returning_nine_interval_all_parameter_temporal_profile
#print axioms returning_nine_interval_all_parameter_equal_ports_lift_parity
end NeutralNineCap.EightBulkNineIntervalTemporalCarryAllParameters
