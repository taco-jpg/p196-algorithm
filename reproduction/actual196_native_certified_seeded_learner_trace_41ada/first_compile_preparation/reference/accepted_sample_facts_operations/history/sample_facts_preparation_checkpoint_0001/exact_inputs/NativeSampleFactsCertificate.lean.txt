import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation

/-!
Finite semantic certificates for the exact sample-facts premise.

The certificate rows name the existing typed native Requests. Their fact words
are exactly Request.sample.word, the same value consumed by checkSampleCall.
The supplied Facts must equal the ordered row projection, including empty
implication, required-state and forbidden-state fields. Duplicates are retained.

A positive row is supported by the original accepted seed and a checked folded
forward chain containing that exact requested word. A negative row is supported
by checkBadChain starting at that exact word. Its terminal stored word is a
Ready FiniteBad predecessor, not merely an integer that is already palindromic.
An empty negative tail still requires Ready and FiniteBad at the starting word;
it does not interpret a singleton native integer chain as rejection evidence.

The existing forwardChain_accepted and badChain_rejected theorems supply all
chain semantics. No chain induction or reverse-add/fold correspondence is
reproved here. Closed M, Safe M and acceptance of the exact original seed remain
explicit. No accepting closed/safe DFA is asserted to exist.

Successful add_positive/add_negative execution alone is not this certificate.
Authentic call capture, canonical Python argument conversion, integer-chain
parsing, the relation between supplied integers and these folded words, entry
cache/final-pool authenticity, exceptions and solver effects remain external.
The final endpoint removes FactsSound only after this independent finite check.
-/ 
namespace Agent104.DFASafety.NativeCNF.NativeSampleFactsCertificate

open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate PrefixAcceptanceContinuation EdgeAcceptanceContinuation
open NativeAcceptanceCacheTrace NativeSampleUnitContinuation

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The exact seed word already used by the constructor and seeded endpoints. -/
def seedWord : Word := ⟨[7], some 18⟩

/-- The tail is a folded forward path from the seed for a positive row.
For a negative row it follows this request and ends at a bad predecessor. -/
structure SampleFactWitness where
  request : Request
  tail : List Word

def factWord (row : SampleFactWitness) : Word :=
  row.request.sample.word

structure Certificate where
  positive : List SampleFactWitness
  negative : List SampleFactWitness

/-- Exact ordered facts, with no silently supplied implication/state facts. -/
def witnessedFacts (certificate : Certificate) : Facts :=
  { positive := certificate.positive.map factWord
    negative := certificate.negative.map factWord
    implications := []
    required := []
    forbidden := [] }

def checkPositive (row : SampleFactWitness) : Bool :=
  checkForwardChain seedWord row.tail &&
    decide (factWord row ∈ seedWord :: row.tail)

def checkNegative (row : SampleFactWitness) : Bool :=
  checkBadChain (factWord row) row.tail

/-- Check every row and the entire supplied Facts record, in its exact order.
No semantic acceptance proposition or DFA-selected label appears in this check. -/
def checkSampleFacts (facts : Facts) (certificate : Certificate) : Bool :=
  decide (facts = witnessedFacts certificate) &&
    (certificate.positive.all checkPositive &&
      certificate.negative.all checkNegative)

/-- Derive the CURRENT five-field FactsSound for the same supplied DFA.
The accepted forward and bad-chain APIs are applied without new chain proofs. -/
theorem checked_sample_facts_sound {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word))
    (facts : Facts) (certificate : Certificate)
    (hcheck : checkSampleFacts facts certificate = true) :
    FactsSound M facts := by
  have hparts :
      decide (facts = witnessedFacts certificate) = true ∧
      certificate.positive.all checkPositive = true ∧
      certificate.negative.all checkNegative = true := by
    simpa only [checkSampleFacts, Bool.and_eq_true] using hcheck
  have hfacts : facts = witnessedFacts certificate := of_decide_eq_true hparts.1
  subst facts
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    change w ∈ certificate.positive.map factWord at hw
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hw
    have hrowCheck := List.all_eq_true.mp hparts.2.1 row hrow
    have hrowParts :
        checkForwardChain seedWord row.tail = true ∧
        decide (factWord row ∈ seedWord :: row.tail) = true := by
      simpa only [checkPositive, Bool.and_eq_true] using hrowCheck
    exact forwardChain_accepted M hc seedWord row.tail hrowParts.1 hseed
      (factWord row) (of_decide_eq_true hrowParts.2)
  · intro w hw
    change w ∈ certificate.negative.map factWord at hw
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hw
    have hrowCheck := List.all_eq_true.mp hparts.2.2 row hrow
    change checkBadChain (factWord row) row.tail = true at hrowCheck
    exact badChain_rejected M hc hs (factWord row) row.tail hrowCheck
  · intro edge hedge
    change edge ∈ ([] : List (Word × Word)) at hedge
    cases hedge
  · intro entry hentry
    change entry ∈ ([] : List (List Nat × Nat)) at hentry
    cases hentry
  · intro entry hentry
    change entry ∈ ([] : List (List Nat × Nat)) at hentry
    cases hentry

/-- The existing exact successful sample trace now consumes checked facts
instead of an opaque FactsSound hypothesis. Pool, label, assignment, call order
and duplicate/cache-hit behavior are inherited unchanged from its endpoint. -/
theorem checked_certified_sample_trace {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word))
    (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (facts : Facts) (certificate : Certificate)
    (hcertificate : checkSampleFacts facts certificate = true)
    (pool : PhysicalKey → Nat) (label : Nat → Atom N)
    (cache : SampleCache) (calls : List SampleCall)
    (hcache : cacheCheck pool cache.numeric = true)
    (htrace : checkSampleTrace facts pool label cache calls = true)
    (old : Std.Sat.CNF Nat)
    (hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old) :
    cacheCheck pool (sampleTraceAfter cache calls).numeric = true ∧
    Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)
      (old ++ sampleTraceDelta N pool cache calls) := by
  exact checked_sample_trace_preserves_same_assignment M rc x facts
    (checked_sample_facts_sound M hc hs hseed facts certificate hcertificate)
    pool label cache calls hcache htrace old hold

end Agent104.DFASafety.NativeCNF.NativeSampleFactsCertificate
