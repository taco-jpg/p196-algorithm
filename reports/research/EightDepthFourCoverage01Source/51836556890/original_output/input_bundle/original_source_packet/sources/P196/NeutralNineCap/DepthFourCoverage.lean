import P196.NeutralNineCap.DepthThreeCoverage
import P196.NeutralNineCap.RangeAssemblies.DepthThreeSource
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4

/-! A concrete physical consumer of the depth-four source checks.
The accepted depth-two retained certificate supplies the inverse proof.
The accepted depth-three source certificate constructs domain-four coverage.
A complete depth-four check remains an explicit premise: no pending finite
range is asserted, no prefix is promoted to a complete cap, and no head or
original196 conclusion is claimed. All physical rows, their same omitted-tail
carry, and the complete original 304*k period are preserved.
This source has not been compiled or accepted. -/
namespace NeutralNineCap.DepthFourCoverage

open P196.FiniteRankCertificate P196.PackedRankData P196.CertifiedKeptRank
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkDepthChainProduction
open NeutralNineCap.EightBulkDomainHierarchy
open NeutralNineCap.EightBulkPeriodicPrefixErasure
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPrefixCertificateWalk

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

/-- This is the existing accepted depth-two inverse, not a new finite check. -/
abbrev productionInverse : D2Inverse :=
  EightBulkDepthTwoProduction.all_retained_inverse
    NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range

/-- Every time of the original depth-four walk is covered.
No depth-four source check or chosen inverse proof is needed for this
coverage theorem; its inverse argument remains universal. -/
theorem periodic_walk_covered (hI : D2Inverse)
    (k : Nat) (P : Nat → List Nat) (b : Nat → Nat) (hk : 0<k)
    (hw : PeriodicPrefixWalk 4 k P b) :
    ∀ t, ∃ i : Fin (domain4 hI).count,
      (domain4 hI).vertex i=stateAt P b t := by
  have he : PeriodicPrefixWalk 3 k (erasedRows P) (erasedInlet P b) :=
    periodic_prefix_erasure 3 k P b hw
  exact lift_walk_covered (depth := 3) (by decide)
    (domain3 hI) (cache3 hI) (rank3 hI) (out3 hI)
    (all_source_checks3 hI
      (NeutralNineCap.RangeAssemblies.DepthThreeSource.full_range hI))
    (kept3 hI) (candidateLookup3 hI) (inverse3 hI)
    (certifiedRank_zero_cover (rawRank3 hI) (kept3 hI) (candidateLookup3 hI))
    k P b hk hw
    (NeutralNineCap.DepthThreeCoverage.periodic_walk_covered hI k
      (erasedRows P) (erasedInlet P b) hk he)

/-- Once the complete depth-four source certificate is supplied, every
actual physical prefix belongs to the exact retained set. The inlet is
the reverse exit carry of the same omitted source tail. This conclusion
does not construct a physical return or certify the retained heads. -/
theorem returning_prefix_in_kept
    (h4 : ValidRange (sourceCheck4 productionInverse) 0
      (domain4 productionInverse).count)
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (hR : NeutralNineCap.EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 4≤(R 0).length) :
    ∀ t, ∃ j : Fin NeutralNineCap.RetainedTreeRecovered.Depth4.retainedCount,
      (domain4 productionInverse).vertex (kept4 productionInverse j)=
        stateAt (prefixRow 4 (304*k) R) (omittedCarry 4 (304*k) R) t := by
  have hw := returning_prefix_walk 4 k R hk hR hwidth
  let C := checkedGraph (depth := 4) (by decide)
    (domain4 productionInverse) (cache4 productionInverse)
    (rank4 productionInverse) (out4 productionInverse)
    (all_source_checks4 productionInverse h4)
  exact periodic_walk_in_kept 4 k
    (prefixRow 4 (304*k) R) (omittedCarry 4 (304*k) R) hk hw C
    NeutralNineCap.RetainedTreeRecovered.Depth4.retainedCount
    (kept4 productionInverse)
    (certifiedRank_zero_cover (rawRank4 productionInverse)
      (kept4 productionInverse) (candidateLookup4 productionInverse))
    (periodic_walk_covered productionInverse k
      (prefixRow 4 (304*k) R) (omittedCarry 4 (304*k) R) hk hw)

#print axioms NeutralNineCap.DepthFourCoverage.periodic_walk_covered
#print axioms NeutralNineCap.DepthFourCoverage.returning_prefix_in_kept
end NeutralNineCap.DepthFourCoverage
