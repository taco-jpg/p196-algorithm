import HybridProfileRankIndex
import HybridProfileWitnessPart1
import HybridProfileWitnessPart2
import HybridProfileWitnessPart3
import HybridProfileWitnessPart4
import HybridProfileWitnessPart5
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def fullWitnessBlocks : List (List (Array (Nat × Nat × Option Nat × Nat))) := fullWitnessPart1 ++ fullWitnessPart2 ++ fullWitnessPart3 ++ fullWitnessPart4 ++ fullWitnessPart5
def fullWit (x : FinalCell (223*29)) : Nat × Nat × Option Nat × Nat :=
  let (a,b) := unpack fullHead29.positive x.1
  let i := fullRankIndex a b
  if i<622 then (fastLookup 16 fullWitnessBlocks i)[x.2.val]! else (0,0,none,0)
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
