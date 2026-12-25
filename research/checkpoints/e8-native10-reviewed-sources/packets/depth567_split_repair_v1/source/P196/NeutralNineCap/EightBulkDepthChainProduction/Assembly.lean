import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth7
import P196.NeutralNineCap.EightBulkHeadRigidityAssembly

/-! Explicitly new Assembly source split, version 1.
The selected declarations are copied from the preserved b141 monolith.
Historical split bytes were unavailable in the bounded locator search.
All original proof parameters 和 complete-range obligations are retained.
This source establishes no concrete finite certificate. -/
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

#print axioms NeutralNineCap.EightBulkDepthChainProduction.candidate_counts
#print axioms NeutralNineCap.EightBulkDepthChainProduction.source_predicates_proof_irrel
#print axioms NeutralNineCap.EightBulkDepthChainProduction.head_rigid_seven_of_ranges
#print axioms NeutralNineCap.EightBulkDepthChainProduction.head_rigid_seven_of_complete_ranges
end NeutralNineCap.EightBulkDepthChainProduction
