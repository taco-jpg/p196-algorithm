import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Lookup
import P196.PeriodicCapReturn.Full684QuadCertificate.PhysicalPeriod

/-! Physical consumers of the shared sparse certificate implementation.
The zero-color premise is proved for every lookup result, without assumptions
on array sorting, lookup completeness, or the particular retained dataset.
Complete numerical checkB, actual cap rows, and width at least five remain
explicit. No numerical equation, cap exclusion, or seed196 claim is supplied.
This source has not been compiled. -/
namespace PeriodicCapReturn.Full684QuadCertificate.SparsePhysicalPeriod
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk
open Cut2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every label returned by the shared sparse representation has color zero.
Missing entries still return none; this theorem asserts no domain coverage. -/
theorem sparseCertificate_color_zero
    (rows : Nat → Array SparseEntry) (periods : Array PeriodEntry)
    (t : Nat) (A : List Nat) (l : Label)
    (h : (sparseCertificate rows periods).label t A=some l) :
    l.color=0 := by
  by_cases hlen : A.length=4
  · exact findLabel_color_zero (rows t) (packedCode A) 32 0 (rows t).size l
      (by simpa only [sparseCertificate,if_pos hlen] using h)
  · have hn : (none : Option Label)=some l := by
      simpa only [sparseCertificate,if_neg hlen] using h
    cases hn

/-- The same sparse certificate can force the heads of all actual physical
rows at any positive period divisible by228, once the complete original
Boolean check and width-five premise have been proved. -/
theorem checked_sparse_forces_physical_heads
    (rows : Nat → Array SparseEntry) (periods : Array PeriodEntry)
    (s : Fin 3) (period : Nat) (hp : 0<period) (hclock : period%228=0)
    (hcheck : checkB (sparseCertificate rows periods) s.val
      (rootsFromPairs (RightRootSixteen.rootPairs s.val))=true)
    (R : Nat → List Nat) (hw : 5≤(R 0).length)
    (h : RightCaps period (fun t=>tile t s.val) R) :
    ∀ t, t<period → (R t).headD 0=cell t s.val := by
  exact PhysicalPeriod.checked_zero_forces_physical_heads
    (sparseCertificate rows periods) s period hp hclock hcheck
    (fun t A l hl => sparseCertificate_color_zero rows periods t A l hl)
    R hw h

#print axioms sparseCertificate_color_zero
#print axioms checked_sparse_forces_physical_heads
end PeriodicCapReturn.Full684QuadCertificate.SparsePhysicalPeriod
