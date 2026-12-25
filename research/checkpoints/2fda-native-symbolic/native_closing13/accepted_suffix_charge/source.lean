import P196.NeutralNineCap.EightBulkRootCharge

/-! SOURCE ONLY. A necessary charge for suffix removal between two complete
returns in the same original frames. Both charge equations come from their
genuine closing edges. No new normalizer, finite table, width assumption or
boundary-carry choice is introduced.

The append premise is needed only at the original root. The later corollaries
retain the stronger all-time cap-only deletion premise explicitly.
-/
namespace NeutralNineCap.EightBulkSuffixPeelCharge

open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000

/-- If two original returned families have append-related roots, their
difference has the neutral suffix charge determined by its own parity. -/
theorem returning_root_append_charge
    (k : Nat) (R S : Nat → List Nat) (T : List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (hS : EightBulkMass.ReturningRightCaps (304*k) S)
    (hroot : R 0=S 0++T) :
    alternatingSum T%11=(2*(1-paritySign T.length))%11 := by
  have hr := EightBulkRootCharge.returning_right_cap_root_charge k R hk hR
  have hs := EightBulkRootCharge.returning_right_cap_root_charge k S hk hS
  rw [hroot,alternatingSum_append,List.length_append,paritySign_add] at hr
  rcases paritySign_cases (S 0).length with hsign|hsign <;>
    rcases paritySign_cases T.length with htail|htail
  all_goals
    simp [hsign,htail] at hr hs ⊢ <;> omega

theorem returning_root_append_charge_even
    (k : Nat) (R S : Nat → List Nat) (T : List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (hS : EightBulkMass.ReturningRightCaps (304*k) S)
    (hroot : R 0=S 0++T) (hpar : T.length%2=0) :
    alternatingSum T%11=0 := by
  have hc := returning_root_append_charge k R S T hk hR hS hroot
  simpa [paritySign_mod,hpar] using hc

theorem returning_root_append_charge_odd
    (k : Nat) (R S : Nat → List Nat) (T : List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (hS : EightBulkMass.ReturningRightCaps (304*k) S)
    (hroot : R 0=S 0++T) (hpar : T.length%2=1) :
    alternatingSum T%11=4 := by
  have hc := returning_root_append_charge k R S T hk hR hS hroot
  simpa [paritySign_mod,hpar] using hc

/-- A cap-only deletion preserves the complete fixed bulk, even if S0
is empty. The six-cell root suffix has charge-3 instead of0. -/
theorem no_six_tail_returning_suffix_deletion
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (S T : Nat → List Nat)
    (hdelete : ∀ t, t<304*k → R t=S t++T t)
    (hzero : T 0=[9,9,5,5,1,4]) :
    ¬EightBulkMass.ReturningRightCaps (304*k) S := by
  intro hS
  have hroot : R 0=S 0++[9,9,5,5,1,4] := by
    simpa only [hzero] using hdelete 0 (by omega)
  have hc := returning_root_append_charge_even k R S [9,9,5,5,1,4]
    hk hR hS hroot (by decide)
  have hsum : alternatingSum [9,9,5,5,1,4]=(-3:Int) := by rfl
  rw [hsum] at hc
  omega

/-- The complete zero-seven/eight-cell suffix has charge-10, so it cannot
be deleted through the whole family while preserving the original return. -/
theorem no_eight_tail_returning_suffix_deletion
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (S T : Nat → List Nat)
    (hdelete : ∀ t, t<304*k → R t=S t++T t)
    (hzero : T 0=[0,7,9,9,5,5,1,4]) :
    ¬EightBulkMass.ReturningRightCaps (304*k) S := by
  intro hS
  have hroot : R 0=S 0++[0,7,9,9,5,5,1,4] := by
    simpa only [hzero] using hdelete 0 (by omega)
  have hc := returning_root_append_charge_even k R S [0,7,9,9,5,5,1,4]
    hk hR hS hroot (by decide)
  have hsum : alternatingSum [0,7,9,9,5,5,1,4]=(-10:Int) := by rfl
  rw [hsum] at hc
  omega

#print axioms returning_root_append_charge
#print axioms returning_root_append_charge_even
#print axioms returning_root_append_charge_odd
#print axioms no_six_tail_returning_suffix_deletion
#print axioms no_eight_tail_returning_suffix_deletion
end NeutralNineCap.EightBulkSuffixPeelCharge
