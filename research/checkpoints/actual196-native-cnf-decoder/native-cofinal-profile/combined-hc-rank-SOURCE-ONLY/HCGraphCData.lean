import HCGraphCBlocks1
import HCGraphCBlocks2
import HCGraphCBlocks3
import HCGraphCBlocks4
import HCGraphCBlocks5
import HCGraphCBlocks6
import HCGraphCBlocks7
import HCGraphCBlocks8
import HCGraphCBlocks9
import HCGraphCBlocks10
import HCMinRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
abbrev HCGraphCCount := 2331
def hcGraphCNodeBlocks : List (List (MixedNode HCStates (223*145))) := hcGraphCNodePart1 ++ hcGraphCNodePart2 ++ hcGraphCNodePart3 ++ hcGraphCNodePart4 ++ hcGraphCNodePart5 ++ hcGraphCNodePart6 ++ hcGraphCNodePart7 ++ hcGraphCNodePart8 ++ hcGraphCNodePart9 ++ hcGraphCNodePart10
def hcGraphCParentBlocks : List (List (Fin HCGraphCCount × Nat × Nat)) := hcGraphCParentPart1 ++ hcGraphCParentPart2 ++ hcGraphCParentPart3 ++ hcGraphCParentPart4 ++ hcGraphCParentPart5 ++ hcGraphCParentPart6 ++ hcGraphCParentPart7 ++ hcGraphCParentPart8 ++ hcGraphCParentPart9 ++ hcGraphCParentPart10
def hcGraphCMarkedBlocks : List (List Bool) := hcGraphCMarkedPart1 ++ hcGraphCMarkedPart2 ++ hcGraphCMarkedPart3 ++ hcGraphCMarkedPart4 ++ hcGraphCMarkedPart5 ++ hcGraphCMarkedPart6 ++ hcGraphCMarkedPart7 ++ hcGraphCMarkedPart8 ++ hcGraphCMarkedPart9 ++ hcGraphCMarkedPart10
def hcGraphCPredBlocks : List (List (Fin HCGraphCCount × Nat × Nat)) := hcGraphCPredPart1 ++ hcGraphCPredPart2 ++ hcGraphCPredPart3 ++ hcGraphCPredPart4 ++ hcGraphCPredPart5 ++ hcGraphCPredPart6 ++ hcGraphCPredPart7 ++ hcGraphCPredPart8 ++ hcGraphCPredPart9 ++ hcGraphCPredPart10
def hcGraphCMaskBlocks : List (List Nat) := hcGraphCMaskPart1 ++ hcGraphCMaskPart2 ++ hcGraphCMaskPart3 ++ hcGraphCMaskPart4 ++ hcGraphCMaskPart5 ++ hcGraphCMaskPart6 ++ hcGraphCMaskPart7 ++ hcGraphCMaskPart8 ++ hcGraphCMaskPart9 ++ hcGraphCMaskPart10
def hcGraphCNode (i : Fin HCGraphCCount) := fastLookup 16 hcGraphCNodeBlocks i.val
def hcGraphCParent (i : Fin HCGraphCCount) := fastLookup 16 hcGraphCParentBlocks i.val
def hcGraphCMarked (i : Fin HCGraphCCount) := fastLookup 16 hcGraphCMarkedBlocks i.val
def hcGraphCPred (i : Fin HCGraphCCount) := fastLookup 16 hcGraphCPredBlocks i.val
def hcGraphCMask (i : Fin HCGraphCCount) := fastLookup 16 hcGraphCMaskBlocks i.val
instance hcGraphCDecArc (a b : MixedNode HCStates (223*145)) (q o : Nat) : Decidable (MixedArc hcProfile center2Profile a b q o) := inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ hcProfile.step a.2.1 q=b.2.1 ∧ center2Profile.step a.2.2 o=b.2.2))
def hcGraphCReachCheck (i : Fin HCGraphCCount) : Prop := i.val=0 ∨ ((hcGraphCParent i).1.val<i.val ∧ MixedArc hcProfile center2Profile (hcGraphCNode (hcGraphCParent i).1) (hcGraphCNode i) (hcGraphCParent i).2.1 (hcGraphCParent i).2.2)
instance hcGraphCDecReach (i : Fin HCGraphCCount) : Decidable (hcGraphCReachCheck i) := inferInstanceAs (Decidable (i.val=0 ∨ ((hcGraphCParent i).1.val<i.val ∧ MixedArc hcProfile center2Profile (hcGraphCNode (hcGraphCParent i).1) (hcGraphCNode i) (hcGraphCParent i).2.1 (hcGraphCParent i).2.2)))
/-- If the marked predecessor is exactly the already checked nonorigin
    reach parent (same vertex AND input/output labels), reuse that arc. -/
def hcGraphCPredCheck (i : Fin HCGraphCCount) : Prop := hcGraphCMarked i=true → hcGraphCMarked (hcGraphCPred i).1=true ∧
    ((hcGraphCPred i=hcGraphCParent i ∧ i.val≠0) ∨ MixedArc hcProfile center2Profile (hcGraphCNode (hcGraphCPred i).1) (hcGraphCNode i) (hcGraphCPred i).2.1 (hcGraphCPred i).2.2)
instance hcGraphCDecPred (i : Fin HCGraphCCount) : Decidable (hcGraphCPredCheck i) := inferInstanceAs (Decidable (hcGraphCMarked i=true → hcGraphCMarked (hcGraphCPred i).1=true ∧ ((hcGraphCPred i=hcGraphCParent i ∧ i.val≠0) ∨ MixedArc hcProfile center2Profile (hcGraphCNode (hcGraphCPred i).1) (hcGraphCNode i) (hcGraphCPred i).2.1 (hcGraphCPred i).2.2)))
/-- A bit is certified only when an original finish row has a legal
    terminal slot and strictly decreases the min projection rank. -/
def hcGraphCLowerRow (i : Fin HCGraphCCount) (z : Fin 11) (r : FinishRow) : Bool :=
  if hs : r.slot<11 then decide (hcRankC (center2Profile.run (hcGraphCNode i).2.2 r.extra.toList,⟨r.slot,hs⟩)<hcMinRank ((hcGraphCNode i).2.1,z)) else false

def hcGraphCMaskGate (i : Fin HCGraphCCount) : Prop := hcGraphCMask i=0 ∨ hcGraphCMarked i=true ∧
  (List.finRange 11).all (fun z => if (hcGraphCMask i).testBit z.val then (finishRows (hcGraphCNode i).1.val z.val).any (hcGraphCLowerRow i z) else true)=true
instance hcGraphCDecMaskGate (i : Fin HCGraphCCount) : Decidable (hcGraphCMaskGate i) := inferInstanceAs (Decidable (hcGraphCMask i=0 ∨ hcGraphCMarked i=true ∧ (List.finRange 11).all (fun z => if (hcGraphCMask i).testBit z.val then (finishRows (hcGraphCNode i).1.val z.val).any (hcGraphCLowerRow i z) else true)=true))

theorem hcGraphC_origin : hcGraphCNode 0=mixedOrigin hcProfile center2Profile := by decide +kernel
#print axioms hcGraphC_origin
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
