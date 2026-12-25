import P196.NeutralNineCap.EightBulkFiniteCertificate
import P196.NeutralNineCap.EightBulkFrameCache

/-! A total raw cache whose lookup does not require a domain-wide
correctness table. Every supplied entry carries a checked original raw
equality. Only matching class, cells and inlet may use that entry.
A miss or mismatch uses the already verified fastRaw formula. -/
namespace NeutralNineCap.EightBulkGuardedRawCache

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkRawCachePilot
open NeutralNineCap.EightBulkFiniteCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000

/-- Entries may come from any checked literal batch or symbolic raw
recurrence. An output list without this equality is not an entry. -/
structure CheckedCase where
  row : SavedCase
  correct : prefixFrame (rightFrameAt row.t.val)
    (word row.t.val++row.cells) row.inlet=row.expected

def sameInput (c : SavedCase) (s : Vertex) : Bool :=
  decide (EightBulkFrameCache.rawClass c.t=EightBulkFrameCache.rawClass s.phase ∧
    c.cells=s.cells ∧ c.inlet=s.bit)

/-- The candidate selection is arbitrary. Both failure branches preserve
the exact original response through the accepted suffix formula. -/
def guardedRaw (s : Vertex) (candidate : Option CheckedCase) : List Nat :=
  match candidate with
  | none => fastRaw s.phase s.cells s.bit
  | some c =>
    if sameInput c.row s then c.row.expected else fastRaw s.phase s.cells s.bit

/-- No completeness, injectivity or correctness premise is imposed on the
lookup. Only the actual displayed cells and inlet need their usual bounds. -/
theorem guardedRaw_eq (s : Vertex) (candidate : Option CheckedCase)
    (hbound : bounded s.cells) (hbit : s.bit≤1) :
    guardedRaw s candidate=
      prefixFrame (rightFrameAt s.phase.val) (word s.phase.val++s.cells) s.bit := by
  have hreverse : bounded s.cells.reverse := by
    simpa only [bounded,List.mem_reverse] using hbound
  have hc : exitCarry s.cells.reverse s.bit≤1 :=
    exit_bound s.cells.reverse s.bit hbit hreverse
  have hf := (raw_fast s.phase s.cells s.bit hc).symm
  cases candidate with
  | none => exact hf
  | some c =>
    by_cases hm : sameInput c.row s=true
    · have heq : EightBulkFrameCache.rawClass c.row.t=
          EightBulkFrameCache.rawClass s.phase ∧
          c.row.cells=s.cells ∧ c.row.inlet=s.bit :=
        of_decide_eq_true hm
      rw [guardedRaw,if_pos hm]
      have he := c.correct
      rw [heq.2.1,heq.2.2] at he
      exact he.symm.trans
        (EightBulkFrameCache.raw_of_same_class c.row.t s.phase
          s.cells s.bit heq.1 hc)
    · simpa only [guardedRaw,if_neg hm] using hf

/-- Exact target geometry remains independent of the raw lookup. Complete
candidateSuccessors checks must use this cache itself, including fallback. -/
def cache {depth : Nat} (D : Domain depth)
    (lookup : Fin D.count → Option CheckedCase) : ExactCache D where
  raw := fun i => guardedRaw (D.vertex i) (lookup i)
  known := EightBulkFrameCache.known
  crop := EightBulkFrameCache.crop
  raw_eq := fun i => guardedRaw_eq (D.vertex i) (lookup i)
    (D.shape i).2.1 (D.shape i).2.2
  known_eq := EightBulkFrameCache.known_eq
  crop_eq := EightBulkFrameCache.crop_eq
  crop_bound := EightBulkFrameCache.crop_bound

#print axioms guardedRaw_eq
end NeutralNineCap.EightBulkGuardedRawCache
