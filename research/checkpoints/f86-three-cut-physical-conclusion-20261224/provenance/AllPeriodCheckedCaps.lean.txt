import P196.PeriodicCapReturn.RightPeriodHeadDescent
import P196.PeriodicCapReturn.RightWidthPeriods
import P196.PeriodicCapReturn.Full684QuadCertificate.SparsePhysicalPeriod

/-! Conditional exclusion of every positive228-compatible spatial-three
right-cap return. A complete original Boolean certificate equation remains
required at each spatial cut. The equations are independent of the chosen
physical return period; no actual cap rows are identified.
This source is uncompiled and proves no numerical certificate equation.
It makes no assertion about the actual196 trajectory. -/
namespace PeriodicCapReturn.Full684QuadCertificate.AllPeriodCheckedCaps
open N228SpatialThreeBulk
open Cut2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The three complete zero-color checks suffice at every compatible period.
The original physical width theorem and strict cap-width descent are reused. -/
theorem no_right_caps_of_checked_zero_certificates
    (C : Fin 3 → Certificate)
    (hcheck : ∀ s : Fin 3, checkB (C s) s.val
      (rootsFromPairs (RightRootSixteen.rootPairs s.val))=true)
    (hzero : ∀ (s : Fin 3) t A l, (C s).label t A=some l → l.color=0) :
    ∀ (period : Nat), 0<period → period%228=0 →
      ∀ (s : Fin 3) (R : Nat → List Nat),
        ¬RightCaps period (fun t=>tile t s.val) R := by
  intro period hp hclock
  apply RightPeriodHeadDescent.no_caps_of_width_and_head_forcing_period
    period hp hclock
  · intro s R h
    exact RightWidthPeriods.returning_right_width_ge_five_period
      s period hp hclock R h
  · intro s R h hw
    exact PhysicalPeriod.checked_zero_forces_physical_heads
      (C s) s period hp hclock (hcheck s) (hzero s) R hw h

/-- The sparse representation supplies zero colors structurally.
The only certificate premises are the three complete original checkB
equations. No sorting or lookup-coverage assumption is added. -/
theorem no_right_caps_of_checked_sparse_certificates
    (rows : Fin 3 → Nat → Array SparseEntry)
    (periods : Fin 3 → Array PeriodEntry)
    (hcheck : ∀ s : Fin 3, checkB (sparseCertificate (rows s) (periods s)) s.val
      (rootsFromPairs (RightRootSixteen.rootPairs s.val))=true) :
    ∀ (period : Nat), 0<period → period%228=0 →
      ∀ (s : Fin 3) (R : Nat → List Nat),
        ¬RightCaps period (fun t=>tile t s.val) R := by
  exact no_right_caps_of_checked_zero_certificates
    (fun s=>sparseCertificate (rows s) (periods s)) hcheck
    (fun s t A l h =>
      SparsePhysicalPeriod.sparseCertificate_color_zero
        (rows s) (periods s) t A l h)

#print axioms no_right_caps_of_checked_zero_certificates
#print axioms no_right_caps_of_checked_sparse_certificates
end PeriodicCapReturn.Full684QuadCertificate.AllPeriodCheckedCaps
