import P196.OriginalCountObserver.StageThirtyThreePrefixFamily
import P196.OriginalCountObserver.StageThirtyThreeWords

namespace P196.OriginalCountObserver.StageThirtyThreeInverseCertificate

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
open P196.OriginalCountObserver.StageThirtyThreeCompactExecution
open P196.OriginalCountObserver.StageThirtyThreePrefixFamily
open P196.OriginalCountObserver.StageThirtyThreeWords
open P196.OriginalCountObserver.FiniteFibreDecisionCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

/-- Balanced half-open intervals. Concrete checks below use this actual
Boolean function, not an assumed meaning of an external mask encoding. -/
inductive CodeSet where
  | empty
  | branch (lo hi : Nat) (left right : CodeSet)

def codeMem : CodeSet → Nat → Bool
  | .empty, _ => false
  | .branch lo hi left right, n =>
      if n < lo then codeMem left n
      else if n < hi then true else codeMem right n

def decodedCode (n : Nat) : CompactNode :=
  if n < 3 then .first ⟨n%3, Nat.mod_lt _ (by decide)⟩
  else if n < 11 then .carry ⟨(n-3)%8, Nat.mod_lt _ (by decide)⟩
  else if n < 22137 then
    .parent (.live ⟨(n-11)%481, Nat.mod_lt _ (by decide)⟩
      ⟨((n-11)/481)%46, Nat.mod_lt _ (by decide)⟩)
  else if n < 27428 then
    .parent (.done ⟨((n-22137)/11)%481, Nat.mod_lt _ (by decide)⟩
      (if (n-22137)%11 = 0 then none else
        some ⟨((n-22137)%11-1)%10, Nat.mod_lt _ (by decide)⟩))
  else if n < 27951 then .safe ⟨(n-27428)%523, Nat.mod_lt _ (by decide)⟩
  else if n < 27981 then .guard ⟨(n-27951)%30, Nat.mod_lt _ (by decide)⟩
  else if n < 28462 then .image ⟨(n-27981)%481, Nat.mod_lt _ (by decide)⟩
  else if n < 28471 then .mass ⟨(n-28462)%9, Nat.mod_lt _ (by decide)⟩
  else .residue ⟨(n-28471)%11, Nat.mod_lt _ (by decide)⟩

/-- A finite carrier with a balanced lookup. Lookup success is proved to
give membership; no injectivity or global enumeration premise is used. -/
inductive CarrierTree where
  | empty
  | branch (key index : Nat) (left right : CarrierTree)

def carrierValues : CarrierTree → List CompactNode
  | .empty => []
  | .branch key _ left right =>
      carrierValues left ++ decodedCode key :: carrierValues right

def carrierFind : CarrierTree → Nat → Option CompactNode
  | .empty, _ => none
  | .branch key _ left right, n =>
      if n < key then carrierFind left n
      else if key < n then carrierFind right n else some (decodedCode key)

def carrierIndex : CarrierTree → Nat → Option Nat
  | .empty, _ => none
  | .branch key index left right, n =>
      if n < key then carrierIndex left n
      else if key < n then carrierIndex right n else some index

inductive WordBits where
  | leaf (bits : Nat)
  | split (pivot : Nat) (left right : WordBits)

def wordAt : WordBits → Nat → Nat
  | .leaf bits, _ => bits
  | .split pivot left right, n =>
      if n < pivot then wordAt left n else wordAt right n

def bitAllowed (carrier : CarrierTree) (bits : WordBits) (s : CompactNode) : Bool :=
  match carrierIndex carrier (code s) with
  | none => false
  | some i => decide ((wordAt bits (i/64) / 2^(i%64))%2 = 1)

def makeQuery (carrier : CarrierTree) (allowed : WordBits)
    (hits : List CodeSet) : Query CompactNode where
  count := hits.length
  allowed := bitAllowed carrier allowed
  hit i s := codeMem (hits.get i) (code s)

theorem carrier_find_mem (tree : CarrierTree) (n : Nat) (s : CompactNode)
    (h : carrierFind tree n = some s) : s ∈ carrierValues tree := by
  induction tree generalizing n s with
  | empty => cases h
  | branch key index left right ihLeft ihRight =>
    simp only [carrierFind] at h
    split at h
    · exact List.mem_append.mpr (Or.inl (ihLeft n s h))
    · split at h
      · exact List.mem_append.mpr
          (Or.inr (List.mem_cons_of_mem (decodedCode key) (ihRight n s h)))
      · have he : decodedCode key = s := Option.some.inj h
        cases he
        exact List.mem_append.mpr (Or.inr List.mem_cons_self)

theorem run_echo_members (xs : List Nat)
    (hx : ∀ a, a ∈ xs → a < 19) :
    CompactNode.mass (massObserver.run massObserver.start xs) ∈
      run nextFast xs compactInitial ∧
    CompactNode.residue (residueObserver.run residueObserver.start xs) ∈
      run nextFast xs compactInitial := by
  rw [runFast_exact xs hx, compact_run_exact]
  constructor
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl List.mem_cons_self)))))))))))))
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_cons_self))))))))))))))

theorem echo_forces (q : Query CompactNode) (m : Fin 9) (r : Fin 11)
    (hMass : ∀ a : Fin 9, q.allowed (.mass a) = true → a = m)
    (hResidue : ∀ a : Fin 11, q.allowed (.residue a) = true → a = r)
    (xs : List Nat) (hx : Eligible 4 xs)
    (ht : test q (run nextFast xs compactInitial) = true) :
    massObserver.run massObserver.start xs = m ∧
    residueObserver.run residueObserver.start xs = r := by
  have he := run_echo_members xs hx.2.1
  have hh := (test_exact q _).mp ht
  exact ⟨hMass _ (hh.1 _ he.1), hResidue _ (hh.1 _ he.2)⟩

theorem supported_zero_lookup (tree : CarrierTree)
    (h : ∀ s, s ∈ compactInitial → carrierFind tree (code s) = some s) :
    Supported nextFast compactInitial 0 (carrierValues tree) := by
  apply supported_zero
  intro s hs
  exact carrier_find_mem tree (code s) s (h s hs)

theorem supported_succ_lookup (before after : CarrierTree) (n : Nat)
    (hBefore : Supported nextFast compactInitial n (carrierValues before))
    (hStep : ∀ a : Fin 19, (n = 0 → 0 < a.val) →
      ∀ s, s ∈ carrierValues before →
      ∀ t, t ∈ nextFast a.val s → carrierFind after (code t) = some t) :
    Supported nextFast compactInitial (n+1) (carrierValues after) := by
  apply supported_succ nextFast compactInitial (carrierValues before)
    (carrierValues after) n hBefore
  intro a ha s hs t ht
  exact carrier_find_mem after (code t) t (hStep a ha s hs t ht)

theorem pullback_from_sources (a : Nat) (carrier : List CompactNode)
    (parent child : Query CompactNode)
    (choose : Fin child.count → Fin parent.count)
    (hAllowed : ∀ s, s ∈ carrier →
      (∀ t, t ∈ nextFast a s → parent.allowed t = true) →
      child.allowed s = true)
    (hHits : ∀ i : Fin child.count, ∀ s, s ∈ carrier →
      (∀ t, t ∈ nextFast a s → parent.allowed t = true) →
      (∃ t, t ∈ nextFast a s ∧ parent.hit (choose i) t = true) →
      child.hit i s = true) :
    PullbackCheck nextFast a carrier parent child := by
  exact ⟨hAllowed, fun i => ⟨choose i, hHits i⟩⟩

#print axioms carrier_find_mem
#print axioms run_echo_members
#print axioms echo_forces
#print axioms supported_zero_lookup
#print axioms supported_succ_lookup
#print axioms pullback_from_sources

end P196.OriginalCountObserver.StageThirtyThreeInverseCertificate
