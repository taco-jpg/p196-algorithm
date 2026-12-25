import P196.NeutralNineCap.EightBulkEvenCharge

/-! Absolute phase-one alternating charge of the SAME complete E8 return.
The accepted even-window identity is combined with the accepted literal
frame-zero identity.  The target-right singleton is the fixed frame field,
not a coefficient chosen from the next cap.  No cap existence, shorter
period, independently selected carry, or fixed-charge premise is added.

SOURCE ONLY: this new consequence has not been compiled.  Its sole direct
import is the accepted EvenCharge module; all original complete-return
guards and the closing edge are retained.
-/
namespace NeutralNineCap.EightBulkPhaseOneCharge

open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
open Agent2Exterior PaperMod11
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkMass
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkEvenCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "savedPhaseChargeEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "savedPhaseChargeWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "savedPhaseChargePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

private theorem first_word_charge : alternatingSum (word 1)=11 := by rfl

private theorem phase_zero_charge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) :
    alternatingSum (periodicRow (304*k) R 1)%11=
      (10-4*paritySign (R 0).length)%11 := by
  have ha := savedPhaseChargeEdge k R hk h 0
  have hR : bounded (periodicRow (304*k) R 0) := by
    intro x hx
    exact ha.1 x (List.mem_append_right (word 0) hx)
  have hwidth0 := savedPhaseChargeWidth k R hk h 0
  have hwidth1 := savedPhaseChargeWidth k R hk h 1
  have heven : (tableFrame (0%76)).highLeft0.length=1 := by
    rw [Nat.zero_mod,frame0_eq]
    rfl
  have hc := right_even_window_charge 0 (periodicRow (304*k) R 0) hR heven
  have hwin : frameWindow (rightFrameAt 0)
      (word 0++periodicRow (304*k) R 0)=
      (word 1++periodicRow (304*k) R 1)++[5] := by
    simpa only [rightFrameAt,Nat.zero_mod,frame0_eq,
      PeriodicCapGluing.rightFrame,f0,List.replicate_zero,List.nil_append]
      using ha.2.2.1
  have hsign : paritySign (word 0++periodicRow (304*k) R 0).length=
      paritySign (R 0).length := by
    rw [List.length_append,(savedPhaseChargePorts 0).1,hwidth0,paritySign_add]
    change (1:Int)*paritySign (R 0).length=paritySign (R 0).length
    exact Int.one_mul _
  rw [hwin,hsign] at hc
  simp only [Nat.zero_mod,frame0_eq] at hc
  change alternatingSum ((word 1++periodicRow (304*k) R 1)++[5])%11=
    ((1:Int)-0+9+paritySign (R 0).length*(1+0))%11 at hc
  simp only [alternatingSum_append,List.length_append,
    (savedPhaseChargePorts 1).1,hwidth1,paritySign_add,first_word_charge] at hc
  change ((11:Int)+paritySign 8*alternatingSum (periodicRow (304*k) R 1)+
      (paritySign 8*paritySign (R 0).length)*5)%11=
    ((1:Int)-0+9+paritySign (R 0).length*(1+0))%11 at hc
  rcases paritySign_cases (R 0).length with hs | hs <;>
    rw [hs] at hc ⊢ <;> change
      ((11:Int)+1*alternatingSum (periodicRow (304*k) R 1)+
        (1*_) *5)%11=_ at hc <;> omega

/-- Every actual phase-one row has residue six at even cap width and
residue three at odd cap width.  All rows are read modulo the original
positive 304*k period, including offsets beyond its first lap. -/
theorem phase_one_absolute_charge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) (j : Nat) :
    alternatingSum (periodicRow (304*k) R (1+304*j))%11=
      if (R 0).length%2=0 then (6:Int) else 3 := by
  rw [← phase_one_lap_charge k R hk h j,phase_zero_charge k R hk h,
    paritySign_mod]
  by_cases hp : (R 0).length%2=0
  · simp only [hp,ite_true]
    omega
  · simp only [hp,ite_false]
    omega

#print axioms phase_one_absolute_charge

end NeutralNineCap.EightBulkPhaseOneCharge
