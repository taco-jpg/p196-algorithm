import H3IncomingLocal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Literal original full-HC paired edges for the selected alternate
    source and one small downstream local path. Not a full cover. -/
def h3aN0 : MixedNode HCStates HCStates := (0, 0, 0)
def h3aN1 : MixedNode HCStates HCStates := (12, 8702, 17402)
def h3aN2 : MixedNode HCStates HCStates := (23, 81800, 99037)
def h3aN3 : MixedNode HCStates HCStates := (1, 308852, 99037)
def h3aN4 : MixedNode HCStates HCStates := (1, 308852, 342943)
def h3aN5 : MixedNode HCStates HCStates := (1, 17402, 26250)
def h3aN6 : MixedNode HCStates HCStates := (1, 99037, 28448)
def h3aN7 : MixedNode HCStates HCStates := (1, 342943, 95817)
def h3aN8 : MixedNode HCStates HCStates := (1, 342943, 95797)
def h3aN9 : MixedNode HCStates HCStates := (12, 342943, 95798)
def h3aN10 : MixedNode HCStates HCStates := (1, 26250, 48151)
def h3aN11 : MixedNode HCStates HCStates := (1, 28424, 245784)
def h3aN12 : MixedNode HCStates HCStates := (1, 28452, 485516)
def h3aN13 : MixedNode HCStates HCStates := (12, 28448, 233209)
def h3aN14 : MixedNode HCStates HCStates := (34, 95734, 409819)
def h3aN15 : MixedNode HCStates HCStates := (23, 95798, 468654)
def h3aN16 : MixedNode HCStates HCStates := (12, 28427, 493886)
def h3aN17 : MixedNode HCStates HCStates := (34, 95734, 233209)
theorem h3aArc0 : MixedArc hcProfile hcProfile h3aN0 h3aN1 1 3 := by decide +kernel
theorem h3aArc1 : MixedArc hcProfile hcProfile h3aN1 h3aN2 10 0 := by decide +kernel
theorem h3aArc2 : MixedArc hcProfile hcProfile h3aN2 h3aN3 1 3 := by decide +kernel
theorem h3aArc3 : MixedArc hcProfile hcProfile h3aN3 h3aN3 0 0 := by decide +kernel
theorem h3aArc4 : MixedArc hcProfile hcProfile h3aN2 h3aN4 3 7 := by decide +kernel
theorem h3aArc5 : MixedArc hcProfile hcProfile h3aN4 h3aN4 4 8 := by decide +kernel
theorem h3aArc6 : MixedArc hcProfile hcProfile h3aN0 h3aN5 3 6 := by decide +kernel
theorem h3aArc7 : MixedArc hcProfile hcProfile h3aN5 h3aN6 0 0 := by decide +kernel
theorem h3aArc8 : MixedArc hcProfile hcProfile h3aN6 h3aN7 7 14 := by decide +kernel
theorem h3aArc9 : MixedArc hcProfile hcProfile h3aN7 h3aN8 8 16 := by decide +kernel
theorem h3aArc10 : MixedArc hcProfile hcProfile h3aN8 h3aN8 8 16 := by decide +kernel
theorem h3aArc11 : MixedArc hcProfile hcProfile h3aN8 h3aN9 8 17 := by decide +kernel
theorem h3aArc12 : MixedArc hcProfile hcProfile h3aN0 h3aN10 6 12 := by decide +kernel
theorem h3aArc13 : MixedArc hcProfile hcProfile h3aN10 h3aN11 5 10 := by decide +kernel
theorem h3aArc14 : MixedArc hcProfile hcProfile h3aN11 h3aN12 4 8 := by decide +kernel
theorem h3aArc15 : MixedArc hcProfile hcProfile h3aN12 h3aN11 5 10 := by decide +kernel
theorem h3aArc16 : MixedArc hcProfile hcProfile h3aN12 h3aN13 0 1 := by decide +kernel
theorem h3aArc17 : MixedArc hcProfile hcProfile h3aN13 h3aN14 10 1 := by decide +kernel
theorem h3aArc18 : MixedArc hcProfile hcProfile h3aN14 h3aN15 17 15 := by decide +kernel
theorem h3aArc19 : MixedArc hcProfile hcProfile h3aN11 h3aN16 8 17 := by decide +kernel
theorem h3aArc20 : MixedArc hcProfile hcProfile h3aN16 h3aN17 10 1 := by decide +kernel
theorem h3aArc21 : MixedArc hcProfile hcProfile h3aN17 h3aN15 17 15 := by decide +kernel
#print axioms h3aArc0
#print axioms h3aArc1
#print axioms h3aArc2
#print axioms h3aArc3
#print axioms h3aArc4
#print axioms h3aArc5
#print axioms h3aArc6
#print axioms h3aArc7
#print axioms h3aArc8
#print axioms h3aArc9
#print axioms h3aArc10
#print axioms h3aArc11
#print axioms h3aArc12
#print axioms h3aArc13
#print axioms h3aArc14
#print axioms h3aArc15
#print axioms h3aArc16
#print axioms h3aArc17
#print axioms h3aArc18
#print axioms h3aArc19
#print axioms h3aArc20
#print axioms h3aArc21
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
