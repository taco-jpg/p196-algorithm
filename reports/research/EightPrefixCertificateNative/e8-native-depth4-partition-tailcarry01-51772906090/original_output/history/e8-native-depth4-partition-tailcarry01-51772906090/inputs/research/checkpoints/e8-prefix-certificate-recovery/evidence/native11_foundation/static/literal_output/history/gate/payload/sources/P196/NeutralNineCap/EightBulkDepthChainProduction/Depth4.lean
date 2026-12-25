import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3
import P196.NeutralNineCap.RetainedTreeRecovered.Depth4

/-! New depth-four source split, version 1.
The eleven declarations below come from the preserved b141 monolith.
This is a new source version after the historical split bytes were not recovered.
The explicit D2 inverse and complete successor obligations are retained.
No finite range is certified in this module. -/
namespace NeutralNineCap.EightBulkDepthChainProduction

open P196.FiniteRankCertificate P196.PackedRankData P196.CertifiedKeptRank
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkLiftedRawCache

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

abbrev domain4 (hI : D2Inverse) : Domain 4 :=
  liftDomain (domain3 hI) (kept3 hI) (candidateLookup3 hI) (inverse3 hI)

def cache4 (hI : D2Inverse) : ExactCache (domain4 hI) :=
  liftCache (domain3 hI) (cache3 hI) (ports3 hI)
    (kept3 hI) (candidateLookup3 hI) (inverse3 hI)

def ports4 (hI : D2Inverse) : SourcePorts (domain4 hI) :=
  liftPorts (domain3 hI) (ports3 hI)
    (kept3 hI) (candidateLookup3 hI) (inverse3 hI)

def kept4 (hI : D2Inverse) :
    Fin RetainedTreeRecovered.Depth4.retainedCount → Fin (domain4 hI).count :=
  RetainedTreeRecovered.Depth4.keptFor (domain4 hI) (by rfl)

def candidateLookup4 (hI : D2Inverse) :
    Fin (domain4 hI).count → Option (Fin RetainedTreeRecovered.Depth4.retainedCount) :=
  RetainedTreeRecovered.Depth4.candidateLookupFor (domain4 hI) (by rfl)

def rawRank4 (hI : D2Inverse) : Fin (domain4 hI).count → Nat :=
  RetainedTreeRecovered.Depth4.rawRankFor (domain4 hI) (by rfl)

def out4 (hI : D2Inverse) : Fin (domain4 hI).count → Bool :=
  RetainedTreeRecovered.Depth4.outFor (domain4 hI) (by rfl)

def rank4 (hI : D2Inverse) : Fin (domain4 hI).count → Nat :=
  certifiedRank (rawRank4 hI) (kept4 hI) (candidateLookup4 hI)

theorem inverse4 (hI : D2Inverse) :
    ∀ j, candidateLookup4 hI (kept4 hI j)=some j :=
  RetainedTreeRecovered.Depth4.inverseFor (domain4 hI) (by rfl)

/-- Every actual successor uses the SAME production rank at both endpoints,
including the incoming-direction condition at the target. -/
def sourceCheck4 (hI : D2Inverse) : Nat → Bool :=
  checkAt (fun i => (candidateSuccessors (domain4 hI) (cache4 hI) i).all
    (edgeCheck (rank4 hI) (out4 hI) i))

theorem all_source_checks4 (hI : D2Inverse)
    (h : ValidRange (sourceCheck4 hI) 0 (domain4 hI).count) :
    ∀ i, (candidateSuccessors (domain4 hI) (cache4 hI) i).all
      (edgeCheck (rank4 hI) (out4 hI) i)=true :=
  checkAt_all _ h

#print axioms inverse4
#print axioms all_source_checks4
end NeutralNineCap.EightBulkDepthChainProduction
