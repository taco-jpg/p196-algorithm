import H3RefineLocalAcceptance
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Exact literal shared-carry full-HC paired graph for one distinct
    predecessor and two fixed targets. No graph completeness claim. -/
def h3iNode0 : MixedNode HCStates HCStates := (0, 0, 0)
def h3iNode1 : MixedNode HCStates HCStates := (24, 39449, 8702)
def h3iNode2 : MixedNode HCStates HCStates := (33, 211902, 14357)
def h3iNode3 : MixedNode HCStates HCStates := (2, 392794, 90065)
def h3iNode4 : MixedNode HCStates HCStates := (2, 392708, 14357)
def h3iNode5 : MixedNode HCStates HCStates := (5, 295996, 14357)
def h3iNode6 : MixedNode HCStates HCStates := (4, 182460, 14357)
def h3iNode7 : MixedNode HCStates HCStates := (9, 203490, 77449)
def h3iNode8 : MixedNode HCStates HCStates := (5, 296014, 90065)
def h3iNode9 : MixedNode HCStates HCStates := (36, 39449, 8702)
def h3iNode10 : MixedNode HCStates HCStates := (32, 169853, 81800)
def h3iNode11 : MixedNode HCStates HCStates := (2, 392794, 81800)
def h3iNode12 : MixedNode HCStates HCStates := (2, 392708, 308852)
def h3iNode13 : MixedNode HCStates HCStates := (5, 295996, 308852)
def h3iNode14 : MixedNode HCStates HCStates := (5, 296014, 81800)
theorem h3iArc0 : MixedArc hcProfile hcProfile h3iNode0 h3iNode1 10 1 := by decide +kernel
theorem h3iArc1 : MixedArc hcProfile hcProfile h3iNode1 h3iNode2 9 0 := by decide +kernel
theorem h3iArc2 : MixedArc hcProfile hcProfile h3iNode2 h3iNode3 0 10 := by decide +kernel
theorem h3iArc3 : MixedArc hcProfile hcProfile h3iNode3 h3iNode4 0 0 := by decide +kernel
theorem h3iArc4 : MixedArc hcProfile hcProfile h3iNode4 h3iNode4 0 0 := by decide +kernel
theorem h3iArc5 : MixedArc hcProfile hcProfile h3iNode4 h3iNode5 3 3 := by decide +kernel
theorem h3iArc6 : MixedArc hcProfile hcProfile h3iNode1 h3iNode6 2 3 := by decide +kernel
theorem h3iArc7 : MixedArc hcProfile hcProfile h3iNode6 h3iNode7 7 9 := by decide +kernel
theorem h3iArc8 : MixedArc hcProfile hcProfile h3iNode7 h3iNode8 3 10 := by decide +kernel
theorem h3iArc9 : MixedArc hcProfile hcProfile h3iNode8 h3iNode4 0 3 := by decide +kernel
theorem h3iArc10 : MixedArc hcProfile hcProfile h3iNode0 h3iNode9 10 1 := by decide +kernel
theorem h3iArc11 : MixedArc hcProfile hcProfile h3iNode9 h3iNode10 18 10 := by decide +kernel
theorem h3iArc12 : MixedArc hcProfile hcProfile h3iNode10 h3iNode11 0 9 := by decide +kernel
theorem h3iArc13 : MixedArc hcProfile hcProfile h3iNode11 h3iNode12 0 0 := by decide +kernel
theorem h3iArc14 : MixedArc hcProfile hcProfile h3iNode12 h3iNode12 0 0 := by decide +kernel
theorem h3iArc15 : MixedArc hcProfile hcProfile h3iNode12 h3iNode13 3 3 := by decide +kernel
theorem h3iArc16 : MixedArc hcProfile hcProfile h3iNode10 h3iNode14 3 12 := by decide +kernel
theorem h3iArc17 : MixedArc hcProfile hcProfile h3iNode14 h3iNode12 0 3 := by decide +kernel
#print axioms h3iArc0
#print axioms h3iArc1
#print axioms h3iArc2
#print axioms h3iArc3
#print axioms h3iArc4
#print axioms h3iArc5
#print axioms h3iArc6
#print axioms h3iArc7
#print axioms h3iArc8
#print axioms h3iArc9
#print axioms h3iArc10
#print axioms h3iArc11
#print axioms h3iArc12
#print axioms h3iArc13
#print axioms h3iArc14
#print axioms h3iArc15
#print axioms h3iArc16
#print axioms h3iArc17
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
