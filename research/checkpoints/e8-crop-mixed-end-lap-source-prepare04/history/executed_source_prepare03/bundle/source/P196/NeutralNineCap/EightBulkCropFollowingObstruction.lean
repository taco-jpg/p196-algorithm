import P196.NeutralNineCap.EightBulkPrefixReturn

/-! The original E8 crop clock cannot keep a fixed spatial anchor for
eight consecutive edges. This reuses the accepted schedule_table and
only Presburger arithmetic on the existing shift definition. No frame
table is evaluated again, no physical return is excluded, and no cap-head
trace is identified with a crop-following column. -/
namespace NeutralNineCap.EightBulkCropFollowingObstruction

open N76LiteralBridge
open NeutralNineCap.EightBulkRotation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingCropFollowingSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))

private theorem shift_unwrapped (t : Nat) :
    shift t=(10*t/76)%8 := by
  have hnum : 10*t=10*(t%304)+76*(40*(t/304)) := by
    have ht := Nat.mod_add_div t 304
    omega
  have hquot : 10*t/76=10*(t%304)/76+40*(t/304) := by
    rw [hnum]
    exact Nat.add_mul_div_left (10*(t%304)) (40*(t/304)) (by decide)
  have hmultiple : 40*(t/304)=8*(5*(t/304)) := by omega
  unfold shift phase
  rw [hquot,hmultiple,Nat.add_mul_mod_self_left]

private theorem shift_eight_ne (t : Nat) :
    shift (t+8)≠shift t := by
  rw [shift_unwrapped,shift_unwrapped]
  have hlo : 10*t/76+1<=10*(t+8)/76 := by omega
  have hhi : 10*(t+8)/76<=10*t/76+2 := by omega
  omega

private theorem shift_clock (t : Nat) :
    shift (t%304)=shift t := by
  simp only [shift,phase,Nat.mod_mod]

private theorem shift_next_clock (t : Nat) :
    shift (next (t%304))=shift (t+1) := by
  have h : (t%304+1)%304=(t+1)%304 := by omega
  simp only [shift,phase,next,Nat.mod_mod,h]

private theorem zero_crop_shift (t : Nat)
    (hz : (rightFrameAt t).targetLeft.length=0) :
    shift (t+1)=shift t := by
  have h76 : (t%304)%76=t%76 :=
    Nat.mod_mod_of_dvd t (show 76∣304 from ⟨4,rfl⟩)
  have hcrop : (tableFrame ((t%304)%76)).targetLeft.length=0 := by
    rw [h76]
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate] using hz
  have hs := (existingCropFollowingSchedule
    (show Fin 304 from ⟨t%304,Nat.mod_lt _ (by decide)⟩)).2.1
  have hbound : shift (t%304)<8 := by
    unfold shift
    exact Nat.mod_lt _ (by decide)
  rw [hcrop,Nat.add_zero,Nat.mod_eq_of_lt hbound] at hs
  calc
    shift (t+1)=shift (next (t%304)) := (shift_next_clock t).symm
    _=shift (t%304) := hs
    _=shift t := shift_clock t

/-- Every eight-edge window of the original absolute clock contains a
positive target crop. The original304 seam is included. -/
theorem crop_in_eight_edges (t : Nat) :
    ∃ i : Nat, i<8 ∧ 0<(rightFrameAt (t+i)).targetLeft.length := by
  apply Classical.byContradiction
  intro hn
  have hz : ∀ i : Nat, i<8 →
      (rightFrameAt (t+i)).targetLeft.length=0 := by
    intro i hi
    have hp : ¬ 0<(rightFrameAt (t+i)).targetLeft.length :=
      fun hpositive => hn ⟨i,hi,hpositive⟩
    omega
  have hconstant : ∀ n : Nat, n<=8 → shift (t+n)=shift t := by
    intro n
    induction n with
    | zero =>
      intro _
      rfl
    | succ n ih =>
      intro hn8
      have hstep := zero_crop_shift (t+n) (hz n (by omega))
      have hprior := ih (by omega)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hstep.trans hprior
  exact shift_eight_ne t (hconstant 8 (by omega))

/-- A constant spatial anchor cannot satisfy the actual crop-following
equations for eight edges. In particular, a ten-row D13 stencil cannot
be identified with a fixed cap-relative head solely by setting s(i)=9.
This says nothing against an actual moving interior column or a cap. -/
theorem no_fixed_anchor_eight_edges (t c : Nat) :
    ¬ (∀ i : Nat, i<8 →
      c+(rightFrameAt (t+i)).targetLeft.length=c) := by
  intro h
  obtain ⟨i,hi,hcrop⟩ := crop_in_eight_edges t
  have hsame := h i hi
  omega

#print axioms crop_in_eight_edges
#print axioms no_fixed_anchor_eight_edges

end NeutralNineCap.EightBulkCropFollowingObstruction
