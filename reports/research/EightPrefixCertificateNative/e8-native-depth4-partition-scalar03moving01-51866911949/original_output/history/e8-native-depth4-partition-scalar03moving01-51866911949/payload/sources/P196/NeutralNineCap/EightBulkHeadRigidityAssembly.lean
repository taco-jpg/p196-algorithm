import P196.NeutralNineCap.EightBulkDomainHierarchy
import P196.NeutralNineCap.EightBulkGuardedHeadRank
import P196.CertifiedKeptRank

/-! Assemble the exact depth-two through depth-seven certificate chain.
The five intermediate stages use the same guarded rank, selected IDs,
and lookup in their checks and their child domain. All-time coverage is
constructed from the complete base domain; it is not a final premise.
Every finite edge check and retained inverse remains explicit. -/
namespace NeutralNineCap.EightBulkHeadRigidityAssembly

open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkDomainHierarchy
open NeutralNineCap.EightBulkPeriodicPrefixErasure
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPrefixCertificateWalk
open NeutralNineCap.EightBulkGuardedHeadRank
open P196.FiniteRankCertificate P196.CertifiedKeptRank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

/-- A production stage retains one exact collection of data. In particular,
the edge tests cannot use the raw rank while zero coverage uses another
rank, or use one retained lookup while the next domain uses another. -/
structure RetainedStage {depth : Nat} (D : Domain depth) where
  cache : ExactCache D
  rawRank : Fin D.count → Nat
  out : Fin D.count → Bool
  retainedCount : Nat
  kept : Fin retainedCount → Fin D.count
  candidateLookup : Fin D.count → Option (Fin retainedCount)
  inverse : ∀ j, candidateLookup (kept j)=some j
  checks : ∀ i, (candidateSuccessors D cache i).all
    (edgeCheck (certifiedRank rawRank kept candidateLookup) out i)=true

/-- The child includes all nineteen same-carry fibers of every selected
parent. The inverse belongs to the same selected IDs and lookup. -/
abbrev RetainedStage.nextDomain {depth : Nat} {D : Domain depth}
    (S : RetainedStage D) : Domain (depth+1) :=
  liftDomain D S.kept S.candidateLookup S.inverse

private theorem cover_lift {depth : Nat} (hdepth : 0<depth)
    {D : Domain depth} (S : RetainedStage D)
    (k : Nat) (P : Nat → List Nat) (b : Nat → Nat) (hk : 0<k)
    (hw : PeriodicPrefixWalk (depth+1) k P b)
    (hparent : ∀ t, ∃ i, D.vertex i=
      stateAt (erasedRows P) (erasedInlet P b) t) :
    ∀ t, ∃ i : Fin S.nextDomain.count,
      S.nextDomain.vertex i=stateAt P b t := by
  exact lift_walk_covered hdepth D S.cache
    (certifiedRank S.rawRank S.kept S.candidateLookup) S.out S.checks
    S.kept S.candidateLookup S.inverse
    (certifiedRank_zero_cover S.rawRank S.kept S.candidateLookup)
    k P b hk hw hparent

/-- The five complete intermediate checks construct coverage of EVERY
depth-seven row. Each parent inlet is the quotient of the SAME erased
coefficient and inlet. The original full304*k walk is never shortened. -/
theorem all_time_covered_seven
    (S2 : RetainedStage EightBulkBaseDomain.domain)
    (S3 : RetainedStage S2.nextDomain)
    (S4 : RetainedStage S3.nextDomain)
    (S5 : RetainedStage S4.nextDomain)
    (S6 : RetainedStage S5.nextDomain)
    (k : Nat) (P7 : Nat → List Nat) (b7 : Nat → Nat) (hk : 0<k)
    (hw7 : PeriodicPrefixWalk 7 k P7 b7) :
    ∀ t, ∃ i : Fin S6.nextDomain.count,
      S6.nextDomain.vertex i=stateAt P7 b7 t := by
  let P6 := erasedRows P7
  let b6 := erasedInlet P7 b7
  have hw6 : PeriodicPrefixWalk 6 k P6 b6 :=
    periodic_prefix_erasure 6 k P7 b7 hw7
  let P5 := erasedRows P6
  let b5 := erasedInlet P6 b6
  have hw5 : PeriodicPrefixWalk 5 k P5 b5 :=
    periodic_prefix_erasure 5 k P6 b6 hw6
  let P4 := erasedRows P5
  let b4 := erasedInlet P5 b5
  have hw4 : PeriodicPrefixWalk 4 k P4 b4 :=
    periodic_prefix_erasure 4 k P5 b5 hw5
  let P3 := erasedRows P4
  let b3 := erasedInlet P4 b4
  have hw3 : PeriodicPrefixWalk 3 k P3 b3 :=
    periodic_prefix_erasure 3 k P4 b4 hw4
  let P2 := erasedRows P3
  let b2 := erasedInlet P3 b3
  have hw2 : PeriodicPrefixWalk 2 k P2 b2 :=
    periodic_prefix_erasure 2 k P3 b3 hw3
  have hc2 := base_walk_covered k P2 b2 hw2
  have hc3 := cover_lift (by decide) S2 k P3 b3 hk hw3 hc2
  have hc4 := cover_lift (by decide) S3 k P4 b4 hk hw4 hc3
  have hc5 := cover_lift (by decide) S4 k P5 b5 hk hw5 hc4
  have hc6 := cover_lift (by decide) S5 k P6 b6 hk hw6 hc5
  exact cover_lift (by decide) S6 k P7 b7 hk hw7 hc6

/-- Six complete production edge checks, with the five retained inverses,
suffice for the existing HeadRigid7 interface. No all-time cover or
retained-head property is an extra assumption. The final edge tests use
the SAME headGuardedRank as the accepted head theorem. -/
theorem head_rigid_seven
    (S2 : RetainedStage EightBulkBaseDomain.domain)
    (S3 : RetainedStage S2.nextDomain)
    (S4 : RetainedStage S3.nextDomain)
    (S5 : RetainedStage S4.nextDomain)
    (S6 : RetainedStage S5.nextDomain)
    (F7 : ExactCache S6.nextDomain)
    (rawRank7 : Fin S6.nextDomain.count → Nat)
    (out7 : Fin S6.nextDomain.count → Bool)
    (checks7 : ∀ i, (candidateSuccessors S6.nextDomain F7 i).all
      (edgeCheck (headGuardedRank S6.nextDomain rawRank7) out7 i)=true) :
    HeadRigid 7 := by
  intro k P b hk hw
  exact periodic_heads_of_guarded_rank (by decide) S6.nextDomain F7
    rawRank7 out7 checks7 k P b hk hw
    (all_time_covered_seven S2 S3 S4 S5 S6 k P b hk hw)

#print axioms all_time_covered_seven
#print axioms head_rigid_seven
end NeutralNineCap.EightBulkHeadRigidityAssembly
