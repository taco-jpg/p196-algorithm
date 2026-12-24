import P196.NeutralNineCap.EightBulkFiveTail
import P196.NeutralNineCap.EightBulkSeventeenSevenObstruction

/-! The two actual phase5 branches are incompatible with the same
complete returned family. The surviving phase4 row from the seven
obstruction is consumed without adding a prefix-carry hypothesis. -/
namespace NeutralNineCap.EightBulkSeventeenTail
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- No positive304*k actual return has the displayed complete root suffix.
The prefix is arbitrary and the eight-cell collar remains in the source. -/
theorem returning_full_not_seventeen_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[17,9,0,1,1,4]) : False := by
  obtain ⟨_P3,P4,_P5,_h3,_hc3,h4,_hc4,_h5,_hc5⟩ :=
    EightBulkSeventeenSevenObstruction.returning_full_seventeen_five_corridor
      k R hk h P hroot
  apply EightBulkFiveTail.phase_four_nine_fifteen_impossible 0 R P4 h4
  intro t _htlo ht
  have he := h t (by omega)
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
  simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,Nat.zero_mod,
    Nat.add_zero,hm,existingEightTailWordNext] using he

/-- Free-cap form with its actual complete bulk collar retained. -/
theorem returning_cap_not_seventeen_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[17,9,0,1,1,4]) : False := by
  apply returning_full_not_seventeen_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_seventeen_tail
#print axioms returning_cap_not_seventeen_tail
end NeutralNineCap.EightBulkSeventeenTail
