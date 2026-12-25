import P196.NeutralNineCap.EightBulkMixedColumnEndBoundary

/-! The same phase8 response at every complete 304-cell clock lap.
All rows and omitted-tail carries retain the ORIGINAL period304*k.
The rebase below rotates a complete physical return and keeps its closing
edge. It does not impose period304, a new inlet, or a head-rigidity premise.

Source-only continuation of the independently reviewed EndBoundary
response; native verification of this module and its dependencies is pending.
-/
namespace NeutralNineCap.EightBulkLapHeadResponse

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkMixedColumnEndBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingLapHeadCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

private def lapCaps (k : Nat) (R : Nat → List Nat) (j t : Nat) : List Nat :=
  periodicRow (304*k) R (304*j+t)

private theorem lap_caps_mod (k : Nat) (R : Nat → List Nat) (j t : Nat) :
    lapCaps k R j (t%(304*k))=lapCaps k R j t := by
  simp only [lapCaps,periodicRow,Nat.add_mod,Nat.mod_mod]

private theorem lap_periodic_row (k : Nat) (R : Nat → List Nat) (j t : Nat) :
    periodicRow (304*k) (lapCaps k R j) t=
      periodicRow (304*k) R (304*j+t) := by
  change lapCaps k R j (t%(304*k))=lapCaps k R j t
  exact lap_caps_mod k R j t

/-- Rotating by a whole clock lap keeps the original physical period. -/
private theorem lap_caps_returning (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (j : Nat) :
    EightBulkMass.ReturningRightCaps (304*k) (lapCaps k R j) := by
  intro t ht
  have ha := existingMixedEndEdge k R hk h (304*j+t)
  have hc : (304*j+t)%304=t%304 := by omega
  have hcn : (304*j+t+1)%304=(t+1)%304 := by omega
  have hf := existingEightCutFrameCongr (304*j+t) t hc
  have hw := existingEightCutWordCongr (304*j+t) t hc
  have hwn := existingEightCutWordCongr (304*j+t+1) (t+1) hcn
  change Accept (rightFrameAt (304*j+t))
    (word (304*j+t)++periodicRow (304*k) R (304*j+t))
    (word (304*j+t+1)++periodicRow (304*k) R (304*j+t+1)) at ha
  rw [hf,hw,hwn] at ha
  change Accept (rightFrameAt t) (word t++lapCaps k R j t)
    (word (EightBulkRotation.next t)++lapCaps k R j ((t+1)%(304*k)))
  rw [existingEightCutWordNext t,lap_caps_mod]
  simpa only [lapCaps,Nat.add_assoc] using ha

private theorem lap_caps_width (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (j : Nat) :
    (lapCaps k R j 0).length=(R 0).length := by
  have hw := existingMixedEndWidth k R hk h (304*j)
  simpa only [lapCaps,Nat.add_zero] using hw

private theorem lap_cap_head (k : Nat) (R : Nat → List Nat) (j t : Nat) :
    capHead k (lapCaps k R j) t=capHead k R (304*j+t) := by
  exact congrArg (fun W : List Nat => W.getD 0 0) (lap_periodic_row k R j t)

private theorem lap_omitted_carry (k : Nat) (R : Nat → List Nat) (j t : Nat) :
    omittedCarry 1 (304*k) (lapCaps k R j) t=
      omittedCarry 1 (304*k) R (304*j+t) := by
  have hc : (304*j+t)%304=t%304 := by omega
  have hf := existingEightCutFrameCongr (304*j+t) t hc
  simp only [omittedCarry,lap_periodic_row,hf]

private theorem actual_head_bound (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) :
    capHead k R t<=18 := by
  have he := existingMixedEndEdge k R hk h t
  have hb : bounded (periodicRow (304*k) R t) := by
    intro a ha
    exact he.1 a (List.mem_append_right _ ha)
  exact existingLapHeadCellBound (periodicRow (304*k) R t) hb 0

/-- Every clock lap uses the same actual phase8 response. No restriction
j<k is needed for the periodically indexed original physical rows. -/
theorem lap_phase_eight_head_response (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 1<=(R 0).length) (j : Nat) :
    omittedCarry 1 (304*k) R (304*j+8)<=1 ∧
    capHead k R (304*j+9)=capHead k R (304*j+8)%10+
      (capHead k R (304*j+8)+omittedCarry 1 (304*k) R (304*j+8))/10 := by
  have hs := lap_caps_returning k R hk h j
  have hw : 1<=(lapCaps k R j 0).length := by
    rw [lap_caps_width k R hk h j]
    exact hwidth
  have hr := phase_eight_head_response k (lapCaps k R j) hk hs hw
  simpa only [lap_cap_head,lap_omitted_carry] using hr

/-- Bounded physical source coefficients give a sharp output ceiling.
The value10 occurs exactly at head9 with the same actual tail carry1. -/
theorem lap_phase_eight_head_bounds (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 1<=(R 0).length) (j : Nat) :
    capHead k R (304*j+9)<=10 ∧
    (capHead k R (304*j+9)=10 ↔
      capHead k R (304*j+8)=9 ∧ omittedCarry 1 (304*k) R (304*j+8)=1) := by
  obtain ⟨hb,he⟩ := lap_phase_eight_head_response k R hk h hwidth j
  have hx := actual_head_bound k R hk h (304*j+8)
  constructor
  · omega
  · constructor
    · intro hy
      omega
    · intro hx
      omega

/-- The small-head fixed-pair restriction holds in every original lap. -/
theorem lap_phase_eight_small_head_fixed (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 1<=(R 0).length) (j : Nat)
    (hsmall : capHead k R (304*j+8)<=8) :
    capHead k R (304*j+9)=capHead k R (304*j+8) := by
  obtain ⟨hb,he⟩ := lap_phase_eight_head_response k R hk h hwidth j
  omega

/-- Inside the original return, the formula names the actual stored rows
directly. The carry is the actual omitted tail with the original exterior. -/
theorem lap_phase_eight_actual_rows (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 1<=(R 0).length) (j : Nat) (hj : j<k) :
    exitCarry ((R (304*j+8)).drop 1).reverse (rightFrameAt (304*j+8)).highIn<=1 ∧
    (R (304*j+9)).getD 0 0=(R (304*j+8)).getD 0 0%10+
      ((R (304*j+8)).getD 0 0+
        exitCarry ((R (304*j+8)).drop 1).reverse (rightFrameAt (304*j+8)).highIn)/10 := by
  have ht8 : 304*j+8<304*k := by omega
  have ht9 : 304*j+9<304*k := by omega
  have hr := lap_phase_eight_head_response k R hk h hwidth j
  simpa only [capHead,omittedCarry,periodicRow,
    Nat.mod_eq_of_lt ht8,Nat.mod_eq_of_lt ht9] using hr

#print axioms lap_phase_eight_head_response
#print axioms lap_phase_eight_head_bounds
#print axioms lap_phase_eight_small_head_fixed
#print axioms lap_phase_eight_actual_rows

end NeutralNineCap.EightBulkLapHeadResponse
