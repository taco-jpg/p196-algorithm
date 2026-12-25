import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth5
import P196.NeutralNineCap.RetainedTreeRecovered.Depth6

/-! Explicitly new Depth6 source split, version 1.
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

abbrev domain6 (hI : D2Inverse) : Domain 6 :=
  liftDomain (domain5 hI) (kept5 hI) (candidateLookup5 hI) (inverse5 hI)

def cache6 (hI : D2Inverse) : ExactCache (domain6 hI) :=
  liftCache (domain5 hI) (cache5 hI) (ports5 hI)
    (kept5 hI) (candidateLookup5 hI) (inverse5 hI)

def ports6 (hI : D2Inverse) : SourcePorts (domain6 hI) :=
  liftPorts (domain5 hI) (ports5 hI)
    (kept5 hI) (candidateLookup5 hI) (inverse5 hI)

def kept6 (hI : D2Inverse) :
    Fin RetainedTreeRecovered.Depth6.retainedCount → Fin (domain6 hI).count :=
  RetainedTreeRecovered.Depth6.keptFor (domain6 hI) (by rfl)

def candidateLookup6 (hI : D2Inverse) :
    Fin (domain6 hI).count → Option (Fin RetainedTreeRecovered.Depth6.retainedCount) :=
  RetainedTreeRecovered.Depth6.candidateLookupFor (domain6 hI) (by rfl)

def rawRank6 (hI : D2Inverse) : Fin (domain6 hI).count → Nat :=
  RetainedTreeRecovered.Depth6.rawRankFor (domain6 hI) (by rfl)

def out6 (hI : D2Inverse) : Fin (domain6 hI).count → Bool :=
  RetainedTreeRecovered.Depth6.outFor (domain6 hI) (by rfl)

def rank6 (hI : D2Inverse) : Fin (domain6 hI).count → Nat :=
  certifiedRank (rawRank6 hI) (kept6 hI) (candidateLookup6 hI)

theorem inverse6 (hI : D2Inverse) :
    ∀ j, candidateLookup6 hI (kept6 hI j)=some j :=
  RetainedTreeRecovered.Depth6.inverseFor (domain6 hI) (by rfl)

/-- Every actual successor uses the SAME production rank at both endpoints,
including the incoming-direction condition at the target. -/
def sourceCheck6 (hI : D2Inverse) : Nat → Bool :=
  checkAt (fun i => (candidateSuccessors (domain6 hI) (cache6 hI) i).all
    (edgeCheck (rank6 hI) (out6 hI) i))

theorem all_source_checks6 (hI : D2Inverse)
    (h : ValidRange (sourceCheck6 hI) 0 (domain6 hI).count) :
    ∀ i, (candidateSuccessors (domain6 hI) (cache6 hI) i).all
      (edgeCheck (rank6 hI) (out6 hI) i)=true :=
  checkAt_all _ h

#print axioms NeutralNineCap.EightBulkDepthChainProduction.inverse6
#print axioms NeutralNineCap.EightBulkDepthChainProduction.all_source_checks6
end NeutralNineCap.EightBulkDepthChainProduction
