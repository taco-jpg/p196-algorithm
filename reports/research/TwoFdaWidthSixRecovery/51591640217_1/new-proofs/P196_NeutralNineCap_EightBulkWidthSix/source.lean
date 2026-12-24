import P196.NeutralNineCap.EightBulkWidthSixCertificate

/-! Physical consumer of the eleven-step width-six certificates.
The actual return supplies its opening-head, tail, charge and Root114
filters through the checked Domain adapter. All positive304*k periods are
covered:11<304*k, with no2736-period assumption on the cap rows.
-/
namespace NeutralNineCap.EightBulkWidthSix

open NeutralNineCap.EightBulkMass NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkSmallCaps NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkWidthSixDomain
open NeutralNineCap.EightBulkWidthSixCertificate

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem no_returning_right_caps_of_width_six (k : Nat)
    (R : Nat → List Nat) (hk : 0<k) (hW : (R 0).length=6) :
    ¬ ReturningRightCaps (304*k) R := by
  intro h
  obtain ⟨b,c,d,x,hroot,hfilter⟩ := returning_width_six_root k R hk h hW
  have hf := filtered_six_exhausted ⟨b,hfilter.1⟩ ⟨c,hfilter.2.1⟩ d x hfilter
  change run 11 0 [0,b,c,d,x,4]=none at hf
  have hr := run_prefix_of_returning (304*k) R h 11 (by omega)
  rw [hroot,hf] at hr
  cases hr

theorem no_returning_right_caps2736_of_width_six (R : Nat → List Nat)
    (hW : (R 0).length=6) : ¬ ReturningRightCaps 2736 R :=
  no_returning_right_caps_of_width_six 9 R (by decide) hW

/-- Existing complete row reindexing transports the rejection to every
spatial cut. The transported root width is derived from physical acceptance,
not supplied as a constant-width hypothesis. -/
theorem no_returning_right_caps_of_width_six_all_cuts (k r : Nat)
    (R : Nat → List Nat) (hk : 0<k) (hW : (R 0).length=6) :
    ¬ ReturningRightCapsAt (304*k) r R := by
  intro h
  have ht := returning_to_zero_with_root_width k r R hk h
  have hw : (backShiftCaps (304*k) r R 0).length=6 := ht.2.trans hW
  exact no_returning_right_caps_of_width_six k
    (backShiftCaps (304*k) r R) hk hw ht.1

#print axioms no_returning_right_caps_of_width_six
#print axioms no_returning_right_caps2736_of_width_six
#print axioms no_returning_right_caps_of_width_six_all_cuts
end NeutralNineCap.EightBulkWidthSix
