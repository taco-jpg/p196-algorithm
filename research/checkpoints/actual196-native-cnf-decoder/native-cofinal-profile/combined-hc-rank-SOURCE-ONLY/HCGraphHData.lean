import HCGraphHBlocks1
import HCGraphHBlocks2
import HCGraphHBlocks3
import HCGraphHBlocks4
import HCGraphHBlocks5
import HCGraphHBlocks6
import HCGraphHBlocks7
import HCGraphHBlocks8
import HCMinRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
abbrev HCGraphHCount := 1873
def hcGraphHNodeBlocks : List (List (MixedNode HCStates (223*29))) := hcGraphHNodePart1 ++ hcGraphHNodePart2 ++ hcGraphHNodePart3 ++ hcGraphHNodePart4 ++ hcGraphHNodePart5 ++ hcGraphHNodePart6 ++ hcGraphHNodePart7 ++ hcGraphHNodePart8
def hcGraphHParentBlocks : List (List (Fin HCGraphHCount × Nat × Nat)) := hcGraphHParentPart1 ++ hcGraphHParentPart2 ++ hcGraphHParentPart3 ++ hcGraphHParentPart4 ++ hcGraphHParentPart5 ++ hcGraphHParentPart6 ++ hcGraphHParentPart7 ++ hcGraphHParentPart8
def hcGraphHMarkedBlocks : List (List Bool) := hcGraphHMarkedPart1 ++ hcGraphHMarkedPart2 ++ hcGraphHMarkedPart3 ++ hcGraphHMarkedPart4 ++ hcGraphHMarkedPart5 ++ hcGraphHMarkedPart6 ++ hcGraphHMarkedPart7 ++ hcGraphHMarkedPart8
def hcGraphHPredBlocks : List (List (Fin HCGraphHCount × Nat × Nat)) := hcGraphHPredPart1 ++ hcGraphHPredPart2 ++ hcGraphHPredPart3 ++ hcGraphHPredPart4 ++ hcGraphHPredPart5 ++ hcGraphHPredPart6 ++ hcGraphHPredPart7 ++ hcGraphHPredPart8
def hcGraphHMaskBlocks : List (List Nat) := hcGraphHMaskPart1 ++ hcGraphHMaskPart2 ++ hcGraphHMaskPart3 ++ hcGraphHMaskPart4 ++ hcGraphHMaskPart5 ++ hcGraphHMaskPart6 ++ hcGraphHMaskPart7 ++ hcGraphHMaskPart8
def hcGraphHNode (i : Fin HCGraphHCount) := fastLookup 16 hcGraphHNodeBlocks i.val
def hcGraphHParent (i : Fin HCGraphHCount) := fastLookup 16 hcGraphHParentBlocks i.val
def hcGraphHMarked (i : Fin HCGraphHCount) := fastLookup 16 hcGraphHMarkedBlocks i.val
def hcGraphHPred (i : Fin HCGraphHCount) := fastLookup 16 hcGraphHPredBlocks i.val
def hcGraphHMask (i : Fin HCGraphHCount) := fastLookup 16 hcGraphHMaskBlocks i.val
instance hcGraphHDecArc (a b : MixedNode HCStates (223*29)) (q o : Nat) : Decidable (MixedArc hcProfile fullProfile a b q o) := inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ hcProfile.step a.2.1 q=b.2.1 ∧ fullProfile.step a.2.2 o=b.2.2))
def hcGraphHReachCheck (i : Fin HCGraphHCount) : Prop := i.val=0 ∨ ((hcGraphHParent i).1.val<i.val ∧ MixedArc hcProfile fullProfile (hcGraphHNode (hcGraphHParent i).1) (hcGraphHNode i) (hcGraphHParent i).2.1 (hcGraphHParent i).2.2)
instance hcGraphHDecReach (i : Fin HCGraphHCount) : Decidable (hcGraphHReachCheck i) := inferInstanceAs (Decidable (i.val=0 ∨ ((hcGraphHParent i).1.val<i.val ∧ MixedArc hcProfile fullProfile (hcGraphHNode (hcGraphHParent i).1) (hcGraphHNode i) (hcGraphHParent i).2.1 (hcGraphHParent i).2.2)))
/-- If the marked predecessor is exactly the already checked nonorigin
    reach parent (same vertex AND input/output labels), reuse that arc. -/
def hcGraphHPredCheck (i : Fin HCGraphHCount) : Prop := hcGraphHMarked i=true → hcGraphHMarked (hcGraphHPred i).1=true ∧
    ((hcGraphHPred i=hcGraphHParent i ∧ i.val≠0) ∨ MixedArc hcProfile fullProfile (hcGraphHNode (hcGraphHPred i).1) (hcGraphHNode i) (hcGraphHPred i).2.1 (hcGraphHPred i).2.2)
instance hcGraphHDecPred (i : Fin HCGraphHCount) : Decidable (hcGraphHPredCheck i) := inferInstanceAs (Decidable (hcGraphHMarked i=true → hcGraphHMarked (hcGraphHPred i).1=true ∧ ((hcGraphHPred i=hcGraphHParent i ∧ i.val≠0) ∨ MixedArc hcProfile fullProfile (hcGraphHNode (hcGraphHPred i).1) (hcGraphHNode i) (hcGraphHPred i).2.1 (hcGraphHPred i).2.2)))
/-- A bit is certified only when an original finish row has a legal
    terminal slot and strictly decreases the min projection rank. -/
def hcGraphHLowerRow (i : Fin HCGraphHCount) (z : Fin 11) (r : FinishRow) : Bool :=
  if hs : r.slot<11 then decide (hcRankH (fullProfile.run (hcGraphHNode i).2.2 r.extra.toList,⟨r.slot,hs⟩)<hcMinRank ((hcGraphHNode i).2.1,z)) else false

def hcGraphHMaskGate (i : Fin HCGraphHCount) : Prop := hcGraphHMask i=0 ∨ hcGraphHMarked i=true ∧
  (List.finRange 11).all (fun z => if (hcGraphHMask i).testBit z.val then (finishRows (hcGraphHNode i).1.val z.val).any (hcGraphHLowerRow i z) else true)=true
instance hcGraphHDecMaskGate (i : Fin HCGraphHCount) : Decidable (hcGraphHMaskGate i) := inferInstanceAs (Decidable (hcGraphHMask i=0 ∨ hcGraphHMarked i=true ∧ (List.finRange 11).all (fun z => if (hcGraphHMask i).testBit z.val then (finishRows (hcGraphHNode i).1.val z.val).any (hcGraphHLowerRow i z) else true)=true))

theorem hcGraphH_origin : hcGraphHNode 0=mixedOrigin hcProfile fullProfile := by decide +kernel
#print axioms hcGraphH_origin
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
