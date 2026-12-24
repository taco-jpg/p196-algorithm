import P196.NeutralNineCap.EightBulkBaseDomainCache
import P196.NeutralNineCap.RankDataRecovered.Depth2
import P196.PackedRankData
import P196.CertifiedKeptRank

/-! Production depth-two certificate obligations. Every successor is
generated from the actual domain and exact cache. The same certified rank
is used at both ends of every edge; saved CSR edges are not an input.
The interval consumers below are conditional. No concrete interval has
been checked merely by importing this module. -/
namespace NeutralNineCap.EightBulkDepthTwoProduction

open P196.FiniteRankCertificate P196.PackedRankData
open NeutralNineCap.EightBulkFiniteCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000

abbrev domain : Domain 2 := EightBulkBaseDomain.domain
abbrev cache : ExactCache domain := EightBulkBaseDomainCache.cache
abbrev retainedCount : Nat := RankDataRecovered.Depth2.k

def rawRank : Fin domain.count → Nat := RankDataRecovered.Depth2.rawRank
def kept : Fin retainedCount → Fin domain.count := RankDataRecovered.Depth2.kept
def candidateLookup : Fin domain.count → Option (Fin retainedCount) :=
  RankDataRecovered.Depth2.candidateLookup

/-- The packed direction convention is unchanged: zero means outgoing. -/
def out : Fin domain.count → Bool := RankDataRecovered.Depth2.rawOut

/-- A raw zero is retained only after the SAME selected ID is checked.
This is the rank used by sourceCheck, graph, and the zero-cover theorem. -/
def rank : Fin domain.count → Nat :=
  P196.CertifiedKeptRank.certifiedRank rawRank kept candidateLookup

/-- All actual candidate successors, including incoming-direction
obligations at their targets. An invalid source index fails. -/
def sourceCheck (n : Nat) : Bool :=
  if hn : n<domain.count then
    (candidateSuccessors domain cache ⟨n,hn⟩).all
      (edgeCheck rank out ⟨n,hn⟩)
  else false

/-- The inverse needed by the next canonical nineteen-fiber domain.
The raw candidate lookup is permitted false positives elsewhere. -/
def retainedCheck (n : Nat) : Bool :=
  if hn : n<retainedCount then
    inverseCheck kept candidateLookup ⟨n,hn⟩
  else false

/-- A checked source interval provides the complete actual edge tests
for each index in that interval, without re-evaluating the interval. -/
theorem source_checks_of_range {start count : Nat}
    (h : ValidRange sourceCheck start count)
    (i : Fin domain.count) (hlo : start≤i.val) (hhi : i.val<start+count) :
    (candidateSuccessors domain cache i).all (edgeCheck rank out i)=true := by
  have hc := h i.val hlo hhi
  simpa only [sourceCheck,dif_pos i.isLt] using hc

/-- A checked retained interval supplies the actual retained inverse.
Its proof says nothing about unchecked retained indices. -/
theorem retained_inverse_of_range {start count : Nat}
    (h : ValidRange retainedCheck start count)
    (j : Fin retainedCount) (hlo : start≤j.val) (hhi : j.val<start+count) :
    candidateLookup (kept j)=some j := by
  have hc : inverseCheck kept candidateLookup j=true := by
    simpa only [retainedCheck,dif_pos j.isLt] using h j.val hlo hhi
  exact of_decide_eq_true hc

/-- Full edge coverage requires the ENTIRE original source interval. -/
theorem all_source_checks
    (h : ValidRange sourceCheck 0 domain.count) :
    ∀ i, (candidateSuccessors domain cache i).all (edgeCheck rank out i)=true := by
  intro i
  have hc := ValidRange.fin sourceCheck h i
  simpa only [sourceCheck,dif_pos i.isLt] using hc

/-- Full retained inverse requires the ENTIRE retained interval. -/
theorem all_retained_inverse
    (h : ValidRange retainedCheck 0 retainedCount) :
    ∀ j, candidateLookup (kept j)=some j := by
  intro j
  exact retained_inverse_of_range h j (Nat.zero_le _) (by
    simpa only [Nat.zero_add] using j.isLt)

/-- Zero cover follows from this exact guarded rank, not from a saved
claim that all raw-zero entries occurred in a supplied retained list. -/
theorem rank_zero_cover :
    ∀ i, rank i=0 → ∃ j, kept j=i :=
  P196.CertifiedKeptRank.certifiedRank_zero_cover rawRank kept candidateLookup

/-- Assemble the already accepted graph consumer only after every
production source check has a Lean proof. No CSR is substituted. -/
def graph (h : ValidRange sourceCheck 0 domain.count) : CheckedGraph Vertex Edge :=
  EightBulkFiniteCertificate.checkedGraph (by decide) domain cache rank out
    (all_source_checks h)

#print axioms source_checks_of_range
#print axioms retained_inverse_of_range
#print axioms all_source_checks
#print axioms all_retained_inverse
#print axioms rank_zero_cover
#print axioms graph
end NeutralNineCap.EightBulkDepthTwoProduction
