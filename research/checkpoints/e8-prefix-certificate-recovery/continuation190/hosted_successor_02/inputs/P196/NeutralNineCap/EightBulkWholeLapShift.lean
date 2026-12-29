import P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction

/-! Whole304-lap cyclic translation of the SAME complete right-cap return.
The exact already accepted periodic edge and width suppliers are reused.
This interface transports actual full rows, cap cells and both scans. It
does not assert a forced strip, a shorter period, or a returned-cap witness.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkWholeLapShift
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Reindex the SAME cyclic array by an arbitrary whole304-lap offset. -/
def lapShiftCaps (k j : Nat) (R : Nat → List Nat) (t : Nat) : List Nat :=
  periodicRow (304*k) R (304*j+t)

private theorem add_reduced_index (a t p : Nat) :
    (a+t%p)%p=(a+t)%p := by
  calc
    (a+t%p)%p=(a%p+(t%p)%p)%p := Nat.add_mod _ _ _
    _=(a%p+t%p)%p := by rw [Nat.mod_mod]
    _=(a+t)%p := (Nat.add_mod _ _ _).symm

private theorem shifted_periodic_row (k j : Nat) (R : Nat → List Nat) (t : Nat) :
    periodicRow (304*k) (lapShiftCaps k j R) t=
      periodicRow (304*k) R (304*j+t) := by
  change R ((304*j+t%(304*k))%(304*k))=R ((304*j+t)%(304*k))
  rw [add_reduced_index]

private theorem shifted_frame (j t : Nat) :
    rightFrameAt (304*j+t)=rightFrameAt t :=
  existingEightCutFrameCongr (304*j+t) t (by omega)

private theorem shifted_word (j t : Nat) :
    word (304*j+t)=word t :=
  existingEightCutWordCongr (304*j+t) t (by omega)

private theorem shifted_return
    (k j : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    EightBulkMass.ReturningRightCaps (304*k) (lapShiftCaps k j R) := by
  intro t _ht
  rw [existingEightCutWordNext t]
  have ha := existingPhaseElevenEdge k R hk h (304*j+t)
  have hn : word (304*j+t+1)=word (t+1) := by
    simpa only [Nat.add_assoc] using shifted_word j (t+1)
  have index : (304*j+(t+1)%(304*k))%(304*k)=
      (304*j+t+1)%(304*k) := by
    simpa only [Nat.add_assoc] using add_reduced_index (304*j) (t+1) (304*k)
  change Accept (rightFrameAt t)
    (word t++periodicRow (304*k) R (304*j+t))
    (word (t+1)++periodicRow (304*k) R (304*j+(t+1)%(304*k)))
  unfold periodicRow
  rw [index]
  simpa only [periodicRow,shifted_frame j t,shifted_word j t,hn] using ha

private theorem shifted_width
    (k j : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    (lapShiftCaps k j R 0).length=(R 0).length :=
  existingPhaseElevenWidth k R hk h (304*j+0)

private theorem shifted_full_row (k j : Nat) (R : Nat → List Nat) (t : Nat) :
    fullRow k (lapShiftCaps k j R) t=fullRow k R (304*j+t) := by
  change word t++periodicRow (304*k) (lapShiftCaps k j R) t=
    word (304*j+t)++periodicRow (304*k) R (304*j+t)
  rw [shifted_periodic_row,shifted_word j t]

/-- Every whole304-lap root is the SAME complete return, at the SAME width.
Full cap rows and their actual forward/reverse scans agree at the translated
time; no shorter period or strip-rigidity premise is introduced. -/
theorem returning_whole_lap_shift_actual_interface
    (k j : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    EightBulkMass.ReturningRightCaps (304*k) (lapShiftCaps k j R) ∧
    (lapShiftCaps k j R 0).length=(R 0).length ∧
    (∀ t, periodicRow (304*k) (lapShiftCaps k j R) t=
      periodicRow (304*k) R (304*j+t)) ∧
    (∀ t, fullRow k (lapShiftCaps k j R) t=fullRow k R (304*j+t)) ∧
    (∀ t d, capCell k (lapShiftCaps k j R) t d=capCell k R (304*j+t) d) ∧
    (∀ t i, lowAt (fullRow k (lapShiftCaps k j R) t) (rightFrameAt t).lowIn i=
      lowAt (fullRow k R (304*j+t)) (rightFrameAt (304*j+t)).lowIn i) ∧
    (∀ t i, highAt (fullRow k (lapShiftCaps k j R) t) (rightFrameAt t).highIn i=
      highAt (fullRow k R (304*j+t)) (rightFrameAt (304*j+t)).highIn i) := by
  refine ⟨shifted_return k j R hk h,shifted_width k j R hk h,
    shifted_periodic_row k j R,shifted_full_row k j R,?_,?_,?_⟩
  · intro t d
    unfold capCell
    rw [shifted_periodic_row,shifted_width k j R hk h]
  · intro t i
    rw [shifted_full_row,shifted_frame j t]
  · intro t i
    rw [shifted_full_row,shifted_frame j t]

#print axioms returning_whole_lap_shift_actual_interface
end NeutralNineCap.EightBulkWholeLapShift
