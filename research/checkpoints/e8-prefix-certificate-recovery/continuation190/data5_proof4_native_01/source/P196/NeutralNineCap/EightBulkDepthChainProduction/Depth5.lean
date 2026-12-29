import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RetainedTreeRecovered.Depth5

/-! Explicitly new Depth5 source split, version 1.
The selected declarations are copied from the preserved b141 monolith.
Historical split bytes were unavailable in the bounded locator search.
All original proof parameters 和 complete-range obligations are retained.
This source establishes no concrete finite certificate. -/
namespace NeutralNineCap.EightBulkDepthChainProduction

open P196.FiniteRankCertificate P196.PackedRankData P196.CertifiedKeptRank
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkLiftedRawCache

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

abbrev domain5 (hI : D2Inverse) : Domain 5 :=
  liftDomain (domain4 hI) (kept4 hI) (candidateLookup4 hI) (inverse4 hI)

def cache5 (hI : D2Inverse) : ExactCache (domain5 hI) :=
  liftCache (domain4 hI) (cache4 hI) (ports4 hI)
    (kept4 hI) (candidateLookup4 hI) (inverse4 hI)

def ports5 (hI : D2Inverse) : SourcePorts (domain5 hI) :=
  liftPorts (domain4 hI) (ports4 hI)
    (kept4 hI) (candidateLookup4 hI) (inverse4 hI)

def kept5 (hI : D2Inverse) :
    Fin RetainedTreeRecovered.Depth5.retainedCount → Fin (domain5 hI).count :=
  RetainedTreeRecovered.Depth5.keptFor (domain5 hI) (by rfl)

def candidateLookup5 (hI : D2Inverse) :
    Fin (domain5 hI).count → Option (Fin RetainedTreeRecovered.Depth5.retainedCount) :=
  RetainedTreeRecovered.Depth5.candidateLookupFor (domain5 hI) (by rfl)

def rawRank5 (hI : D2Inverse) : Fin (domain5 hI).count → Nat :=
  RetainedTreeRecovered.Depth5.rawRankFor (domain5 hI) (by rfl)

def out5 (hI : D2Inverse) : Fin (domain5 hI).count → Bool :=
  RetainedTreeRecovered.Depth5.outFor (domain5 hI) (by rfl)

def rank5 (hI : D2Inverse) : Fin (domain5 hI).count → Nat :=
  certifiedRank (rawRank5 hI) (kept5 hI) (candidateLookup5 hI)

theorem inverse5 (hI : D2Inverse) :
    ∀ j, candidateLookup5 hI (kept5 hI j)=some j :=
  RetainedTreeRecovered.Depth5.inverseFor (domain5 hI) (by rfl)

/-- Every actual successor uses the SAME production rank at both endpoints,
including the incoming-direction condition at the target. -/
def sourceCheck5 (hI : D2Inverse) : Nat → Bool :=
  checkAt (fun i => (candidateSuccessors (domain5 hI) (cache5 hI) i).all
    (edgeCheck (rank5 hI) (out5 hI) i))

theorem all_source_checks5 (hI : D2Inverse)
    (h : ValidRange (sourceCheck5 hI) 0 (domain5 hI).count) :
    ∀ i, (candidateSuccessors (domain5 hI) (cache5 hI) i).all
      (edgeCheck (rank5 hI) (out5 hI) i)=true :=
  checkAt_all _ h

#print axioms NeutralNineCap.EightBulkDepthChainProduction.inverse5
#print axioms NeutralNineCap.EightBulkDepthChainProduction.all_source_checks5
end NeutralNineCap.EightBulkDepthChainProduction
