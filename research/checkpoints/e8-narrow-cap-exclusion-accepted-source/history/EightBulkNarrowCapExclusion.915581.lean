import P196.NeutralNineCap.EightBulkLapHeadResponse
import P196.NeutralNineCap.EightBulkEvenCharge
import P196.NeutralNineCap.EightBulkTailCarrySeparation

/-! Width-zero and width-one obstruction for the SAME full physical E8 return.
The accepted odd-phase modulo-eleven synchronization and accepted
no-single-lap consequence are reused. The pending every-lap phase9
head bound makes modulo-eleven equality injective for a one-cell cap.
No larger cap, arbitrary-tail exclusion, or original196 entry is claimed.
-/
namespace NeutralNineCap.EightBulkNarrowCapExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge PaperMod11 Agent2Exterior
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkMixedColumnEndBoundary
open NeutralNineCap.EightBulkLapHeadResponse
open NeutralNineCap.EightBulkEvenCharge
open NeutralNineCap.EightBulkTailCarrySeparation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingNarrowSingleLapOfEqual" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTailCarrySeparation
    `NeutralNineCap.EightBulkTailCarrySeparation.single_lap_of_equal))

private theorem singleton_of_length_one (A : List Nat) (hA : A.length=1) :
    A=[A.getD 0 0] := by
  cases A with
  | nil =>
    change (0:Nat)=1 at hA
    omega
  | cons a A =>
    have hl : A.length=0 := by
      simp only [List.length_cons] at hA
      omega
    have he : A=[] := List.length_eq_zero_iff.mp hl
    rw [he]
    rfl

/-- This is a direct application of the accepted deterministic-return
adapter; its physical propagation proof is not repeated here. -/
private theorem no_adjacent_lap_cap_equality (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (s : Nat) :
    periodicRow (304*k) R s ≠ periodicRow (304*k) R (s+304) := by
  intro he
  have hc : (s+304)%304=s%304 := by omega
  have hw := existingEightCutWordCongr (s+304) s hc
  have hfull : completeRow k R s=completeRow k R (s+304) := by
    simp only [completeRow,hw,he]
  obtain ⟨S,hS⟩ := existingNarrowSingleLapOfEqual k R hk h s hfull
  exact EightBulkMass.no_returning_right_caps304 S hS

/-- Every actual complete positive304*k right-cap return must have at
least two cap coefficients. All original edges, including the closing
edge and actual exterior, remain hypotheses. -/
theorem returning_right_caps_width_at_least_two
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    2≤(R 0).length := by
  by_cases hwide : 2≤(R 0).length
  · exact hwide
  · have hlenA := existingMixedEndWidth k R hk h 9
    have hlenB := existingMixedEndWidth k R hk h (9+304)
    have hne := no_adjacent_lap_cap_equality k R hk h 9
    by_cases hzero : (R 0).length=0
    · have hA : periodicRow (304*k) R 9=[] :=
        List.length_eq_zero_iff.mp (hlenA.trans hzero)
      have hB : periodicRow (304*k) R (9+304)=[] :=
        List.length_eq_zero_iff.mp (hlenB.trans hzero)
      exact False.elim (hne (hA.trans hB.symm))
    · have hone : (R 0).length=1 := by omega
      have hwidth : 1≤(R 0).length := by omega
      have hA : periodicRow (304*k) R 9=[capHead k R 9] :=
        singleton_of_length_one _ (hlenA.trans hone)
      have hB : periodicRow (304*k) R (9+304)=[capHead k R (9+304)] :=
        singleton_of_length_one _ (hlenB.trans hone)
      have ha : capHead k R 9≤10 := by
        simpa only [Nat.mul_zero,Nat.zero_add] using
          (lap_phase_eight_head_bounds k R hk h hwidth 0).1
      have hb : capHead k R (9+304)≤10 := by
        simpa only [Nat.mul_one] using
          (lap_phase_eight_head_bounds k R hk h hwidth 1).1
      have hc := returning_even_target_charge k R hk h 8 1 (by decide)
      change alternatingSum (periodicRow (304*k) R 9)%11=
        alternatingSum (periodicRow (304*k) R (9+304))%11 at hc
      rw [hA,hB] at hc
      simp only [alternatingSum,Int.sub_zero] at hc
      have he : capHead k R 9=capHead k R (9+304) := by omega
      exact False.elim (hne (hA.trans
        ((congrArg (fun a : Nat => [a]) he).trans hB.symm)))

#print axioms returning_right_caps_width_at_least_two

end NeutralNineCap.EightBulkNarrowCapExclusion
