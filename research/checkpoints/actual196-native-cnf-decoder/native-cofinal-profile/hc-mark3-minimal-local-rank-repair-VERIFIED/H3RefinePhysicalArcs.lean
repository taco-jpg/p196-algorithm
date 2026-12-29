import HCHMark3CObstruction
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 5000000

/-- Literal correlated ORIGINAL paired nodes, both observers are full HC.
    Selected local region only; no completeness/global coverage claim. -/
def h3rNode0 : MixedNode HCStates HCStates := (0, 0, 0)
def h3rNode1 : MixedNode HCStates HCStates := (1, 8702, 13052)
def h3rNode2 : MixedNode HCStates HCStates := (1, 14357, 14647)
def h3rNode3 : MixedNode HCStates HCStates := (1, 14357, 27278)
def h3rNode4 : MixedNode HCStates HCStates := (1, 13052, 13343)
def h3rNode5 : MixedNode HCStates HCStates := (12, 14647, 76437)
def h3rNode6 : MixedNode HCStates HCStates := (12, 77739, 76437)
def h3rNode7 : MixedNode HCStates HCStates := (23, 94561, 91083)
def h3rNode8 : MixedNode HCStates HCStates := (12, 27278, 335045)
def h3rNode9 : MixedNode HCStates HCStates := (12, 13343, 35098)
def h3rNode10 : MixedNode HCStates HCStates := (12, 76437, 35098)
def h3rNode11 : MixedNode HCStates HCStates := (34, 91083, 35098)
def h3rNode12 : MixedNode HCStates HCStates := (23, 335045, 35098)
def h3rNode13 : MixedNode HCStates HCStates := (13, 35098, 39449)
def h3rNode14 : MixedNode HCStates HCStates := (13, 35098, 211902)
def h3rNode15 : MixedNode HCStates HCStates := (36, 39449, 8702)
def h3rNode16 : MixedNode HCStates HCStates := (32, 169853, 81800)
def h3rNode17 : MixedNode HCStates HCStates := (14, 392794, 81800)
def h3rNode18 : MixedNode HCStates HCStates := (2, 392794, 81800)
def h3rNode19 : MixedNode HCStates HCStates := (15, 304404, 308852)
theorem h3rArc0 : MixedArc hcProfile hcProfile h3rNode0 h3rNode1 1 2 := by decide +kernel
theorem h3rArc1 : MixedArc hcProfile hcProfile h3rNode1 h3rNode2 0 0 := by decide +kernel
theorem h3rArc2 : MixedArc hcProfile hcProfile h3rNode2 h3rNode2 0 0 := by decide +kernel
theorem h3rArc3 : MixedArc hcProfile hcProfile h3rNode2 h3rNode3 3 6 := by decide +kernel
theorem h3rArc4 : MixedArc hcProfile hcProfile h3rNode0 h3rNode4 2 4 := by decide +kernel
theorem h3rArc5 : MixedArc hcProfile hcProfile h3rNode4 h3rNode5 4 9 := by decide +kernel
theorem h3rArc6 : MixedArc hcProfile hcProfile h3rNode5 h3rNode6 9 9 := by decide +kernel
theorem h3rArc7 : MixedArc hcProfile hcProfile h3rNode6 h3rNode6 9 9 := by decide +kernel
theorem h3rArc8 : MixedArc hcProfile hcProfile h3rNode6 h3rNode7 17 14 := by decide +kernel
theorem h3rArc9 : MixedArc hcProfile hcProfile h3rNode7 h3rNode8 6 14 := by decide +kernel
theorem h3rArc10 : MixedArc hcProfile hcProfile h3rNode0 h3rNode9 4 9 := by decide +kernel
theorem h3rArc11 : MixedArc hcProfile hcProfile h3rNode9 h3rNode10 9 9 := by decide +kernel
theorem h3rArc12 : MixedArc hcProfile hcProfile h3rNode10 h3rNode10 9 9 := by decide +kernel
theorem h3rArc13 : MixedArc hcProfile hcProfile h3rNode10 h3rNode11 14 9 := by decide +kernel
theorem h3rArc14 : MixedArc hcProfile hcProfile h3rNode11 h3rNode12 14 9 := by decide +kernel
theorem h3rArc15 : MixedArc hcProfile hcProfile h3rNode0 h3rNode13 9 10 := by decide +kernel
theorem h3rArc16 : MixedArc hcProfile hcProfile h3rNode13 h3rNode14 9 9 := by decide +kernel
theorem h3rArc17 : MixedArc hcProfile hcProfile h3rNode14 h3rNode14 9 9 := by decide +kernel
theorem h3rArc18 : MixedArc hcProfile hcProfile h3rNode0 h3rNode15 10 1 := by decide +kernel
theorem h3rArc19 : MixedArc hcProfile hcProfile h3rNode15 h3rNode16 18 10 := by decide +kernel
theorem h3rArc20 : MixedArc hcProfile hcProfile h3rNode16 h3rNode17 0 9 := by decide +kernel
theorem h3rArc21 : MixedArc hcProfile hcProfile h3rNode17 h3rNode16 18 9 := by decide +kernel
theorem h3rArc22 : MixedArc hcProfile hcProfile h3rNode16 h3rNode18 0 9 := by decide +kernel
theorem h3rArc23 : MixedArc hcProfile hcProfile h3rNode18 h3rNode19 1 1 := by decide +kernel
theorem h3rArc24 : MixedArc hcProfile hcProfile h3rNode19 h3rNode16 18 10 := by decide +kernel
#print axioms h3rArc0
#print axioms h3rArc1
#print axioms h3rArc2
#print axioms h3rArc3
#print axioms h3rArc4
#print axioms h3rArc5
#print axioms h3rArc6
#print axioms h3rArc7
#print axioms h3rArc8
#print axioms h3rArc9
#print axioms h3rArc10
#print axioms h3rArc11
#print axioms h3rArc12
#print axioms h3rArc13
#print axioms h3rArc14
#print axioms h3rArc15
#print axioms h3rArc16
#print axioms h3rArc17
#print axioms h3rArc18
#print axioms h3rArc19
#print axioms h3rArc20
#print axioms h3rArc21
#print axioms h3rArc22
#print axioms h3rArc23
#print axioms h3rArc24
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
