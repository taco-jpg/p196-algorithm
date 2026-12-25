import P196.NeutralNineCap.EightBulkRawCachePilot

/-! Linear saved-row checking for independent raw-cache certificate chunks.
The previously checked bulk response and exact suffix identity are imported.
No source-domain, successor or graph-rank conclusion is asserted here. -/
namespace NeutralNineCap.EightBulkRawCacheChecks

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkRawCachePilot

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000

def rowCheck (c : SavedCase) : Bool :=
  decide (exitCarry c.cells.reverse c.inlet≤1 ∧
    fastRaw c.t c.cells c.inlet=c.expected)

/-- A list certificate checks each saved row once. Any member is then
transported through the existing exact same-suffix raw identity. -/
theorem exact_of_all (rows : List SavedCase)
    (h : rows.all rowCheck=true) (c : SavedCase) (hc : c∈rows) :
    prefixFrame (rightFrameAt c.t.val) (word c.t.val++c.cells) c.inlet =
      c.expected := by
  have hh := (List.all_eq_true.mp h) c hc
  have hf : exitCarry c.cells.reverse c.inlet≤1 ∧
      fastRaw c.t c.cells c.inlet=c.expected := of_decide_eq_true hh
  exact (raw_fast c.t c.cells c.inlet hf.1).trans hf.2

#print axioms exact_of_all
end NeutralNineCap.EightBulkRawCacheChecks
