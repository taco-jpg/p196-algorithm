import P196.NeutralNineCap.EightBulkBaseDomain
import P196.NeutralNineCap.EightBulkBaseRawCache
import P196.NeutralNineCap.EightBulkLiftedRawCache

/-! The canonical depth-two domain uses the exact two-scalar raw cache.
Both SourcePorts fields belong to the same decoded vertex. This only
installs checked symbolic identities; no rank, retained lookup or edge
certificate is asserted here. -/
namespace NeutralNineCap.EightBulkBaseDomainCache

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkBaseRawCache
open NeutralNineCap.EightBulkLiftedRawCache

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000

def raw (i : Fin EightBulkBaseDomain.domain.count) : List Nat :=
  baseRaw (EightBulkBaseDomain.domain.vertex i).phase
    (i.val%722/38) (i.val%722%38/2) (i.val%722%2)

theorem raw_eq (i : Fin EightBulkBaseDomain.domain.count) :
    raw i=
      prefixFrame (rightFrameAt (EightBulkBaseDomain.domain.vertex i).phase.val)
        (word (EightBulkBaseDomain.domain.vertex i).phase.val++
          (EightBulkBaseDomain.domain.vertex i).cells)
        (EightBulkBaseDomain.domain.vertex i).bit := by
  have hx : i.val%722/38≤18 := by omega
  have hy : i.val%722%38/2≤18 := by omega
  have hb : i.val%722%2≤1 := by omega
  exact base_raw_eq (EightBulkBaseDomain.domain.vertex i).phase
    (i.val%722/38) (i.val%722%38/2) (i.val%722%2) hx hy hb

def cache : ExactCache EightBulkBaseDomain.domain where
  raw := raw
  known := EightBulkFrameCache.known
  crop := EightBulkFrameCache.crop
  raw_eq := raw_eq
  known_eq := EightBulkFrameCache.known_eq
  crop_eq := EightBulkFrameCache.crop_eq
  crop_bound := EightBulkFrameCache.crop_bound

def ports : SourcePorts EightBulkBaseDomain.domain where
  lowExit := fun i => baseLowExit (EightBulkBaseDomain.domain.vertex i).phase
    (i.val%722/38) (i.val%722%38/2)
  lastCoefficient := fun i => i.val%722%38/2
  lowExit_eq := fun i =>
    (base_ports (EightBulkBaseDomain.domain.vertex i).phase
      (i.val%722/38) (i.val%722%38/2)).1
  lastCoefficient_eq := fun i =>
    (base_ports (EightBulkBaseDomain.domain.vertex i).phase
      (i.val%722/38) (i.val%722%38/2)).2

#print axioms raw_eq
#print axioms cache
#print axioms ports
end NeutralNineCap.EightBulkBaseDomainCache
