import P196.NeutralNineCap.EightBulkDomainHierarchy
import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource

/-! Concrete depth-three coverage from the complete depth-two source certificate.
The full-range import must first pass its original strict gate. This module
contains no finite census. It keeps the original full-period walk and the same
selected IDs, exact cache, certified rank, inverse, and quotient inlet. -/
namespace NeutralNineCap.DepthThreeCoverage

open NeutralNineCap.EightBulkDepthChainProduction
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPeriodicPrefixErasure
open NeutralNineCap.EightBulkPrefixCertificateWalk
open NeutralNineCap.EightBulkDomainHierarchy

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

/-- Every time in the original depth-three walk belongs to the canonical
nineteen-fiber domain. Parent membership is proved, not assumed. The chosen
D2 inverse stays universal; no depth-three source check is required here. -/
theorem periodic_walk_covered (hI : D2Inverse)
    (k : Nat) (P : Nat → List Nat) (b : Nat → Nat) (hk : 0<k)
    (hw : PeriodicPrefixWalk 3 k P b) :
    ∀ t, ∃ i : Fin (domain3 hI).count,
      (domain3 hI).vertex i=stateAt P b t := by
  have he : PeriodicPrefixWalk 2 k (erasedRows P) (erasedInlet P b) :=
    periodic_prefix_erasure 2 k P b hw
  exact lift_walk_covered (depth := 2) (by decide)
    EightBulkDepthTwoProduction.domain EightBulkDepthTwoProduction.cache
    EightBulkDepthTwoProduction.rank EightBulkDepthTwoProduction.out
    (EightBulkDepthTwoProduction.all_source_checks
      NeutralNineCap.RangeAssemblies.DepthTwoSource.full_range)
    EightBulkDepthTwoProduction.kept EightBulkDepthTwoProduction.candidateLookup
    hI EightBulkDepthTwoProduction.rank_zero_cover k P b hk hw
    (base_walk_covered k (erasedRows P) (erasedInlet P b) he)

#print axioms NeutralNineCap.DepthThreeCoverage.periodic_walk_covered
end NeutralNineCap.DepthThreeCoverage
