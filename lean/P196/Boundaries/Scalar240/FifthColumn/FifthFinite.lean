import P196.Boundaries.Scalar240.FifthColumn.Certificates.P0
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P1
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P2
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P3
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P4
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P5
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P6
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P7
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P8
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P9
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P10
import P196.Boundaries.Scalar240.FifthColumn.Certificates.P11

namespace W20ScalarT240
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem fifth_nodes_certified (p : Fin 12) (a : Nat)
    (ha : a∈fourthDomain 8 p.val) (w : Fin 19) :
    fifthNodeCertified p.val (19*a+w.val)=true := by
  have hp : p.val=0 ∨ p.val=1 ∨ p.val=2 ∨ p.val=3 ∨ p.val=4 ∨ p.val=5 ∨ p.val=6 ∨ p.val=7 ∨ p.val=8 ∨ p.val=9 ∨ p.val=10 ∨ p.val=11 := by omega
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · rw [hp] at ha ⊢
    exact FifthCertificates.P0.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P1.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P2.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P3.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P4.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P5.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P6.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P7.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P8.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P9.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P10.seed_checked a ha w
  · rw [hp] at ha ⊢
    exact FifthCertificates.P11.seed_checked a ha w

theorem fifth_nodes_checked (p : Fin 12) (a : Nat)
    (ha : a∈fourthDomain 8 p.val) (w : Fin 19) :
    fifthNodeOK p.val (19*a+w.val)=true :=
  fifthNodeCertified_node _ _ (fifth_nodes_certified p a ha w)

theorem fifth_rank_zero_final_checked (p : Fin 12) (a : Nat)
    (ha : a∈fourthDomain 8 p.val) (w : Fin 19)
    (hr : fifthDeletionRank p.val (19*a+w.val)=0) :
    19*a+w.val∈fifthDomain p.val :=
  fifthNodeCertified_final _ _ (fifth_nodes_certified p a ha w) hr

#print axioms fifth_nodes_certified
#print axioms fifth_nodes_checked
#print axioms fifth_rank_zero_final_checked
end W20ScalarT240
