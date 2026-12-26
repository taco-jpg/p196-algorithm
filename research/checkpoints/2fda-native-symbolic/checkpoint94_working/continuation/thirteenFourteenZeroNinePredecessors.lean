import P196.NeutralNineCap.EightBulkThirteenZeroOpeningNext
import P196.NeutralNineCap.EightBulkThirteenFourteenEightCarryProfile

/-! The original zero-carry branch retains its complete late-eight
profile while the genuine predecessor of its thirteen is restricted
to zero or nine. All earlier crop and phase21 witnesses are retained. -/
namespace NeutralNineCap.EightBulkThirteenFourteenZeroNinePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def RootProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenEightCarryProfile.RootProfile R Q ∧
    ∃ T : List Nat, ∃ a : Nat, Q=T++[a] ∧ (a=0 ∨ a=9)

private theorem original_nonempty (R Q : List Nat)
    (h : word 0++R=Q++[13,14,14,13,6,11,10,5,5,5,1,4]) : Q≠[] := by
  intro hnil
  have hh := congrArg (fun L : List Nat => L.headD 0) h
  rw [hnil] at hh
  change (0:Nat)=13 at hh
  exact (by decide : (0:Nat)≠13) hh

theorem returning_full_fourteen_fourteen_zero_nine_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ RootProfile R Q := by
  obtain ⟨Q,hP,hprofile⟩ :=
    EightBulkThirteenFourteenEightCarryProfile.returning_full_fourteen_fourteen_eight_carry_profile
      k R hk h P hroot hzero
  have hcorrelated : EightBulkThirteenFourteenZeroLateProfile.CorrelatedProfile R Q :=
    hprofile.1.1
  have hfullQ : word 0++R 0=Q++[13,14,14,13,6,11,10,5,5,5,1,4] := by
    simpa only [hP,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hQne : Q≠[] := original_nonempty (R 0) Q hfullQ
  rcases List.eq_nil_or_concat Q with hnil|⟨T,a,hQsplit⟩
  · exact False.elim (hQne hnil)
  rw [List.concat_eq_append] at hQsplit
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hOpen : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hQb : bounded Q := fun x hx => hOpen.source_bounded 0 (by decide) x (by
    rw [hfullQ]
    exact List.mem_append_left _ hx)
  obtain ⟨W,Y,N,_Q7,hWindow,hWzero,hAligned,hYzero,hNwindow,_hNcarry,
    _hrow1,_hrow2,hrow3,_hrow7,_hcarry7⟩ := hcorrelated.1
  obtain ⟨_N0,_Q70,_Q8,_P9,_P15,_P7,_P8,_V9,_c,
    _h30,_hc30,_h70,_hc70,_h80,_h90,_hc90,_hcrop,hprefix,
    _h150,_hc150,_hlate,_h9late,_hc,_hcb,_hQ7,_hQ8,_hcrop0,_hP9,_hcb9,_hcases⟩ :=
    hcorrelated.2
  obtain ⟨P5,_P6,_U7,_U8,_V90,_c0,_hc0,_hcb0,hrow5,hzero5,
    _h6,_h7,_hQ70,_hQ80,_hcrop00,_h9,_hP90⟩ := hprefix
  have ha : a=0 ∨ a=9 :=
    EightBulkThirteenZeroOpeningNext.thirteen_zero_opening_next
      X C (fun _ => 9) hOpen rfl Q T W Y N P5 a hQb hQsplit
      hWindow hWzero hAligned hYzero hNwindow hrow3 hrow5 hzero5
  exact ⟨Q,hP,hprofile,T,a,hQsplit,ha⟩

theorem returning_cap_fourteen_fourteen_zero_nine_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ RootProfile R Q := by
  exact returning_full_fourteen_fourteen_zero_nine_predecessor k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms returning_full_fourteen_fourteen_zero_nine_predecessor
#print axioms returning_cap_fourteen_fourteen_zero_nine_predecessor
end NeutralNineCap.EightBulkThirteenFourteenZeroNinePredecessors
