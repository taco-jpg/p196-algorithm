import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.NeutralNineCap.EightBulkHeadRigidityAssembly
import P196.NeutralNineCap.RetainedTreeRecovered.Depth3
import P196.NeutralNineCap.RetainedTreeRecovered.Depth4
import P196.NeutralNineCap.RetainedTreeRecovered.Depth5
import P196.NeutralNineCap.RetainedTreeRecovered.Depth6
import P196.NeutralNineCap.RankDataRecovered.Depth7

/-! Concrete saved depth-two through depth-seven production obligations.
Depth two keeps its frozen packed functions. Depths three through six use
the SAME tree for parent certifiedRank and child domain. The final depth
uses the SAME headGuardedRank in every complete actual successor check.
D2Inverse is a proof parameter; no finite interval is asserted here. -/
namespace NeutralNineCap.EightBulkDepthChainProduction

open P196.FiniteRankCertificate P196.PackedRankData P196.CertifiedKeptRank
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkLiftedRawCache
open NeutralNineCap.EightBulkHeadRigidityAssembly
open NeutralNineCap.EightBulkGuardedHeadRank
open NeutralNineCap.EightBulkPrefixReturn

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

private theorem inverse3 (hI : D2Inverse) :
    ∀ j, candidateLookup3 hI (kept3 hI j)=some j :=
  RetainedTreeRecovered.Depth3.inverseFor (domain3 hI) (by rfl)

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

private theorem inverse4 (hI : D2Inverse) :
    ∀ j, candidateLookup4 hI (kept4 hI j)=some j :=
  RetainedTreeRecovered.Depth4.inverseFor (domain4 hI) (by rfl)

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

private theorem inverse5 (hI : D2Inverse) :
    ∀ j, candidateLookup5 hI (kept5 hI j)=some j :=
  RetainedTreeRecovered.Depth5.inverseFor (domain5 hI) (by rfl)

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

private theorem inverse6 (hI : D2Inverse) :
    ∀ j, candidateLookup6 hI (kept6 hI j)=some j :=
  RetainedTreeRecovered.Depth6.inverseFor (domain6 hI) (by rfl)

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

/-- An out-of-domain Nat source fails. No saved CSR is read. -/
private def checkAt {n : Nat} (f : Fin n → Bool) (i : Nat) : Bool :=
  if hi : i<n then f ⟨i,hi⟩ else false

private theorem checkAt_all {n : Nat} (f : Fin n → Bool)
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

/-- Definitional canonical dimensions only, not a cyclic-state census. -/
theorem candidate_counts (hI : D2Inverse) :
    (domain3 hI).count=78964 ∧ (domain4 hI).count=237443 ∧
    (domain5 hI).count=382470 ∧ (domain6 hI).count=701955 ∧
    (domain7 hI).count=771457 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Future interval theorems may quantify over hI, then be instantiated
once the original D2 inverse is assembled, without repeating a check. -/
theorem source_predicates_proof_irrel (hI hJ : D2Inverse) :
    sourceCheck3 hI=sourceCheck3 hJ ∧ sourceCheck4 hI=sourceCheck4 hJ ∧
    sourceCheck5 hI=sourceCheck5 hJ ∧ sourceCheck6 hI=sourceCheck6 hJ ∧
    sourceCheck7 hI=sourceCheck7 hJ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def stage2 (hI : D2Inverse)
    (checks : ∀ i,
      (candidateSuccessors EightBulkDepthTwoProduction.domain
        EightBulkDepthTwoProduction.cache i).all
        (edgeCheck EightBulkDepthTwoProduction.rank
          EightBulkDepthTwoProduction.out i)=true) :
    RetainedStage EightBulkBaseDomain.domain where
  cache := EightBulkDepthTwoProduction.cache
  rawRank := EightBulkDepthTwoProduction.rawRank
  out := EightBulkDepthTwoProduction.out
  retainedCount := EightBulkDepthTwoProduction.retainedCount
  kept := EightBulkDepthTwoProduction.kept
  candidateLookup := EightBulkDepthTwoProduction.candidateLookup
  inverse := hI
  checks := checks

private def stage3 (hI : D2Inverse)
    (checks : ∀ i, (candidateSuccessors (domain3 hI) (cache3 hI) i).all
      (edgeCheck (rank3 hI) (out3 hI) i)=true) :
    RetainedStage (domain3 hI) where
  cache := cache3 hI
  rawRank := rawRank3 hI
  out := out3 hI
  retainedCount := RetainedTreeRecovered.Depth3.retainedCount
  kept := kept3 hI
  candidateLookup := candidateLookup3 hI
  inverse := inverse3 hI
  checks := checks

private def stage4 (hI : D2Inverse)
    (checks : ∀ i, (candidateSuccessors (domain4 hI) (cache4 hI) i).all
      (edgeCheck (rank4 hI) (out4 hI) i)=true) :
    RetainedStage (domain4 hI) where
  cache := cache4 hI
  rawRank := rawRank4 hI
  out := out4 hI
  retainedCount := RetainedTreeRecovered.Depth4.retainedCount
  kept := kept4 hI
  candidateLookup := candidateLookup4 hI
  inverse := inverse4 hI
  checks := checks

private def stage5 (hI : D2Inverse)
    (checks : ∀ i, (candidateSuccessors (domain5 hI) (cache5 hI) i).all
      (edgeCheck (rank5 hI) (out5 hI) i)=true) :
    RetainedStage (domain5 hI) where
  cache := cache5 hI
  rawRank := rawRank5 hI
  out := out5 hI
  retainedCount := RetainedTreeRecovered.Depth5.retainedCount
  kept := kept5 hI
  candidateLookup := candidateLookup5 hI
  inverse := inverse5 hI
  checks := checks

private def stage6 (hI : D2Inverse)
    (checks : ∀ i, (candidateSuccessors (domain6 hI) (cache6 hI) i).all
      (edgeCheck (rank6 hI) (out6 hI) i)=true) :
    RetainedStage (domain6 hI) where
  cache := cache6 hI
  rawRank := rawRank6 hI
  out := out6 hI
  retainedCount := RetainedTreeRecovered.Depth6.retainedCount
  kept := kept6 hI
  candidateLookup := candidateLookup6 hI
  inverse := inverse6 hI
  checks := checks

/-- All SIX complete production ranges are required. All-time coverage
and the final head property come from the existing generic assembly. -/
theorem head_rigid_seven_of_ranges (hI : D2Inverse)
    (h2 : ValidRange EightBulkDepthTwoProduction.sourceCheck
      0 EightBulkDepthTwoProduction.domain.count)
    (h3 : ValidRange (sourceCheck3 hI) 0 (domain3 hI).count)
    (h4 : ValidRange (sourceCheck4 hI) 0 (domain4 hI).count)
    (h5 : ValidRange (sourceCheck5 hI) 0 (domain5 hI).count)
    (h6 : ValidRange (sourceCheck6 hI) 0 (domain6 hI).count)
    (h7 : ValidRange (sourceCheck7 hI) 0 (domain7 hI).count) :
    HeadRigid 7 :=
  EightBulkHeadRigidityAssembly.head_rigid_seven
    (stage2 hI (EightBulkDepthTwoProduction.all_source_checks h2))
    (stage3 hI (all_source_checks3 hI h3))
    (stage4 hI (all_source_checks4 hI h4))
    (stage5 hI (all_source_checks5 hI h5))
    (stage6 hI (all_source_checks6 hI h6))
    (cache7 hI) (rawRank7 hI) (out7 hI)
    (all_source_checks7 hI h7)

/-- The unchanged complete4156-index D2 retained range supplies hI.
A higher-depth block checked conditionally is instantiated at this proof. -/
theorem head_rigid_seven_of_complete_ranges
    (hInv : ValidRange EightBulkDepthTwoProduction.retainedCheck
      0 EightBulkDepthTwoProduction.retainedCount)
    (h2 : ValidRange EightBulkDepthTwoProduction.sourceCheck
      0 EightBulkDepthTwoProduction.domain.count)
    (h3 : ValidRange (sourceCheck3
      (EightBulkDepthTwoProduction.all_retained_inverse hInv))
      0 (domain3 (EightBulkDepthTwoProduction.all_retained_inverse hInv)).count)
    (h4 : ValidRange (sourceCheck4
      (EightBulkDepthTwoProduction.all_retained_inverse hInv))
      0 (domain4 (EightBulkDepthTwoProduction.all_retained_inverse hInv)).count)
    (h5 : ValidRange (sourceCheck5
      (EightBulkDepthTwoProduction.all_retained_inverse hInv))
      0 (domain5 (EightBulkDepthTwoProduction.all_retained_inverse hInv)).count)
    (h6 : ValidRange (sourceCheck6
      (EightBulkDepthTwoProduction.all_retained_inverse hInv))
      0 (domain6 (EightBulkDepthTwoProduction.all_retained_inverse hInv)).count)
    (h7 : ValidRange (sourceCheck7
      (EightBulkDepthTwoProduction.all_retained_inverse hInv))
      0 (domain7 (EightBulkDepthTwoProduction.all_retained_inverse hInv)).count) :
    HeadRigid 7 :=
  head_rigid_seven_of_ranges
    (EightBulkDepthTwoProduction.all_retained_inverse hInv) h2 h3 h4 h5 h6 h7

#print axioms all_source_checks3
#print axioms all_source_checks4
#print axioms all_source_checks5
#print axioms all_source_checks6
#print axioms all_source_checks7
#print axioms candidate_counts
#print axioms source_predicates_proof_irrel
#print axioms head_rigid_seven_of_ranges
#print axioms head_rigid_seven_of_complete_ranges
end NeutralNineCap.EightBulkDepthChainProduction
