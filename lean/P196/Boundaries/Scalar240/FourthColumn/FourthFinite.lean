import P196.Boundaries.Scalar240.FourthColumn.Certificates.P0
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P1
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P2
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P3
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P4
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P5
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P6
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P7
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P8
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P9
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P10
import P196.Boundaries.Scalar240.FourthColumn.Certificates.P11

/-! The same finite interfaces, assembled from independent phase checks. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem fourth_initial_checked : ∀ p : Fin 12,
    fourthDomain 0 p.val =
      (thirdDomain 4 p.val).flatMap (fun a =>
        (List.range 19).map (fun y => 19*a+y)) := by
  decide +kernel

theorem fourth_prune_checked : ∀ k : Fin 8, ∀ p : Fin 12,
    fourthDomain (k.val+1) p.val = fourthPrune k.val p.val := by
  intro k p
  have hp : p.val=0 ∨ p.val=1 ∨ p.val=2 ∨ p.val=3 ∨ p.val=4 ∨ p.val=5 ∨ p.val=6 ∨ p.val=7 ∨ p.val=8 ∨ p.val=9 ∨ p.val=10 ∨ p.val=11 := by omega
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · simpa only [hp] using FourthCertificates.P0.prune_checked k
  · simpa only [hp] using FourthCertificates.P1.prune_checked k
  · simpa only [hp] using FourthCertificates.P2.prune_checked k
  · simpa only [hp] using FourthCertificates.P3.prune_checked k
  · simpa only [hp] using FourthCertificates.P4.prune_checked k
  · simpa only [hp] using FourthCertificates.P5.prune_checked k
  · simpa only [hp] using FourthCertificates.P6.prune_checked k
  · simpa only [hp] using FourthCertificates.P7.prune_checked k
  · simpa only [hp] using FourthCertificates.P8.prune_checked k
  · simpa only [hp] using FourthCertificates.P9.prune_checked k
  · simpa only [hp] using FourthCertificates.P10.prune_checked k
  · simpa only [hp] using FourthCertificates.P11.prune_checked k

theorem fourth_domain_count :
    (List.range 12).foldl (fun n p => n+(fourthDomain 8 p).length) 0 = 561 := by
  decide +kernel

theorem fourth_projection_checked : ∀ p : Fin 12,
    fourthProjectedPairs p.val = fourthProjectedTable.getD p.val [] := by
  decide +kernel

theorem fourth_projected_pair_count :
    (List.range 12).foldl (fun n p => n+(fourthProjectedPairs p).length) 0 = 130 := by
  decide +kernel

theorem fourth_removed_pairs_checked : ∀ p : Fin 12,
    fourthRemovedPairs p.val = fourthRemovedTable.getD p.val [] := by
  decide +kernel

theorem fourth_removed_pair_count :
    (List.range 12).foldl (fun n p => n+(fourthRemovedPairs p).length) 0 = 12 := by
  decide +kernel

#print axioms fourth_initial_checked
#print axioms fourth_prune_checked
#print axioms fourth_domain_count
#print axioms fourth_projection_checked
#print axioms fourth_projected_pair_count
#print axioms fourth_removed_pairs_checked
#print axioms fourth_removed_pair_count
end W20ScalarT240
