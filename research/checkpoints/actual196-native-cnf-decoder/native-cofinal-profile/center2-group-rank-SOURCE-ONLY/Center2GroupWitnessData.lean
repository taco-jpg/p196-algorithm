import Center2GroupRankIndex
import Center2GroupWitnessPart1
import Center2GroupWitnessPart2
import Center2GroupWitnessPart3
import Center2GroupWitnessPart4
import Center2GroupWitnessPart5
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def center2WitnessBlocks : List (List (Array (Nat × Nat × Option Nat × Nat))) := center2GroupWitnessPart1 ++ center2GroupWitnessPart2 ++ center2GroupWitnessPart3 ++ center2GroupWitnessPart4 ++ center2GroupWitnessPart5
def center2Wit (x : FinalCell (223*145)) : Nat × Nat × Option Nat × Nat :=
  let (a,b) := unpack c2Min.positive x.1
  let i := center2RankIndex a b
  if i<459 then (fastLookup 16 center2WitnessBlocks i)[x.2.val]! else (0,0,none,0)
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
