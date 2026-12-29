import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth6
import P196.NeutralNineCap.RankDataRecovered.Depth7
import P196.NeutralNineCap.EightBulkGuardedHeadRank

/-! Explicitly new Depth7 source split, version 1.
The selected declarations are copied from the preserved b141 monolith.
Historical split bytes were unavailable in the bounded locator search.
All original proof parameters 和 complete-range obligations are retained.
This source establishes no concrete finite certificate. -/
namespace NeutralNineCap.EightBulkDepthChainProduction

open P196.FiniteRankCertificate P196.PackedRankData P196.CertifiedKeptRank
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkLiftedRawCache
open NeutralNineCap.EightBulkGuardedHeadRank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

abbrev domain7 (hI : D2Inverse) : Domain 7 :=
  liftDomain (domain6 hI) (kept6 hI) (candidateLookup6 hI) (inverse6 hI)

def cache7 (hI : D2Inverse) : ExactCache (domain7 hI) :=
  liftCache (domain6 hI) (cache6 hI) (ports6 hI)
    (kept6 hI) (candidateLookup6 hI) (inverse6 hI)

def rawRank7 (hI : D2Inverse) : Fin (domain7 hI).count → Nat :=
  RankDataRecovered.Depth7.rawRank

def out7 (hI : D2Inverse) : Fin (domain7 hI).count → Bool :=
  RankDataRecovered.Depth7.rawOut

def rank7 (hI : D2Inverse) : Fin (domain7 hI).count → Nat :=
  headGuardedRank (domain7 hI) (rawRank7 hI)

/-- Every actual successor uses the SAME production rank at both endpoints,
including the incoming-direction condition at the target. -/
def sourceCheck7 (hI : D2Inverse) : Nat → Bool :=
  checkAt (fun i => (candidateSuccessors (domain7 hI) (cache7 hI) i).all
    (edgeCheck (rank7 hI) (out7 hI) i))

theorem all_source_checks7 (hI : D2Inverse)
    (h : ValidRange (sourceCheck7 hI) 0 (domain7 hI).count) :
    ∀ i, (candidateSuccessors (domain7 hI) (cache7 hI) i).all
      (edgeCheck (rank7 hI) (out7 hI) i)=true :=
  checkAt_all _ h

#print axioms NeutralNineCap.EightBulkDepthChainProduction.all_source_checks7
end NeutralNineCap.EightBulkDepthChainProduction
