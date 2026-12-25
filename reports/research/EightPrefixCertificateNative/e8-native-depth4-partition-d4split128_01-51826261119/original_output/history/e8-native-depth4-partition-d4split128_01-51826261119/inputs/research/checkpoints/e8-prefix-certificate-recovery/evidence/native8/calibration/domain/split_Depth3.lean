import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.NeutralNineCap.RetainedTreeRecovered.Depth3

/-! Depth-three source factoring of the uncompiled depth-chain production module.
All selected declaration bodies are copied unchanged. The D2 inverse remains
an explicit proof parameter. No finite interval is asserted here.
The shared helpers are public so later depth modules can import this module
without repeating declarations. Original higher-depth source remains separate. -/
namespace NeutralNineCap.EightBulkDepthChainProduction

open P196.FiniteRankCertificate P196.PackedRankData P196.CertifiedKeptRank
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkLiftedRawCache

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

abbrev D2Inverse : Prop :=
  ∀ j, EightBulkDepthTwoProduction.candidateLookup
    (EightBulkDepthTwoProduction.kept j)=some j

abbrev domain3 (hI : D2Inverse) : Domain 3 :=
  liftDomain EightBulkDepthTwoProduction.domain
    EightBulkDepthTwoProduction.kept
    EightBulkDepthTwoProduction.candidateLookup hI

def cache3 (hI : D2Inverse) : ExactCache (domain3 hI) :=
  liftCache EightBulkDepthTwoProduction.domain EightBulkDepthTwoProduction.cache
    EightBulkBaseDomainCache.ports EightBulkDepthTwoProduction.kept
    EightBulkDepthTwoProduction.candidateLookup hI

def ports3 (hI : D2Inverse) : SourcePorts (domain3 hI) :=
  liftPorts EightBulkDepthTwoProduction.domain EightBulkBaseDomainCache.ports
    EightBulkDepthTwoProduction.kept
    EightBulkDepthTwoProduction.candidateLookup hI

def kept3 (hI : D2Inverse) :
    Fin RetainedTreeRecovered.Depth3.retainedCount → Fin (domain3 hI).count :=
  RetainedTreeRecovered.Depth3.keptFor (domain3 hI) (by rfl)

def candidateLookup3 (hI : D2Inverse) :
    Fin (domain3 hI).count → Option (Fin RetainedTreeRecovered.Depth3.retainedCount) :=
  RetainedTreeRecovered.Depth3.candidateLookupFor (domain3 hI) (by rfl)

def rawRank3 (hI : D2Inverse) : Fin (domain3 hI).count → Nat :=
  RetainedTreeRecovered.Depth3.rawRankFor (domain3 hI) (by rfl)

def out3 (hI : D2Inverse) : Fin (domain3 hI).count → Bool :=
  RetainedTreeRecovered.Depth3.outFor (domain3 hI) (by rfl)

def rank3 (hI : D2Inverse) : Fin (domain3 hI).count → Nat :=
  certifiedRank (rawRank3 hI) (kept3 hI) (candidateLookup3 hI)

theorem inverse3 (hI : D2Inverse) :
    ∀ j, candidateLookup3 hI (kept3 hI j)=some j :=
  RetainedTreeRecovered.Depth3.inverseFor (domain3 hI) (by rfl)

/-- An out-of-domain Nat source fails. No saved CSR is read. -/
def checkAt {n : Nat} (f : Fin n → Bool) (i : Nat) : Bool :=
  if hi : i<n then f ⟨i,hi⟩ else false

theorem checkAt_all {n : Nat} (f : Fin n → Bool)
    (h : ValidRange (checkAt f) 0 n) : ∀ i, f i=true := by
  intro i
  have hc := ValidRange.fin (checkAt f) h i
  simpa only [checkAt,dif_pos i.isLt] using hc

/-- Every actual successor uses the SAME production rank at both endpoints,
including the incoming-direction condition at the target. -/
def sourceCheck3 (hI : D2Inverse) : Nat → Bool :=
  checkAt (fun i => (candidateSuccessors (domain3 hI) (cache3 hI) i).all
    (edgeCheck (rank3 hI) (out3 hI) i))

theorem all_source_checks3 (hI : D2Inverse)
    (h : ValidRange (sourceCheck3 hI) 0 (domain3 hI).count) :
    ∀ i, (candidateSuccessors (domain3 hI) (cache3 hI) i).all
      (edgeCheck (rank3 hI) (out3 hI) i)=true :=
  checkAt_all _ h


#print axioms inverse3
#print axioms checkAt_all
#print axioms all_source_checks3
end NeutralNineCap.EightBulkDepthChainProduction
