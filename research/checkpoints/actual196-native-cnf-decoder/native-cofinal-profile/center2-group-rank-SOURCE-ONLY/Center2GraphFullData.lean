import Center2FiberData
import MixedGraphCertificate
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
abbrev Center2GraphFullCount := 7
def center2GraphFullNodeBlocks : List (List (MixedNode (223*145) (223*145))) := [
[(0,0,0),(1,729,1314),(12,729,1460),(12,898,6139),(23,3659,5993),(1,12720,1460),(34,3307,14053),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
]
def center2GraphFullParentBlocks : List (List (Fin Center2GraphFullCount × Nat × Nat)) := [
[(0,0,0),(0,5,10),(0,5,11),(1,0,1),(2,10,0),(4,5,11),(3,14,9),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
]
def center2GraphFullMarkedBlocks : List (List Bool) := [
[false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false]
]
def center2GraphFullPredBlocks : List (List (Fin Center2GraphFullCount × Nat × Nat)) := [
[(0,0,0),(5,5,10),(5,5,11),(1,0,1),(2,10,0),(4,5,11),(3,14,9),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0)]
]
def center2GraphFullNode (i : Fin Center2GraphFullCount) := fastLookup 16 center2GraphFullNodeBlocks i.val
def center2GraphFullParent (i : Fin Center2GraphFullCount) := fastLookup 16 center2GraphFullParentBlocks i.val
def center2GraphFullMarked (i : Fin Center2GraphFullCount) := fastLookup 16 center2GraphFullMarkedBlocks i.val
def center2GraphFullPred (i : Fin Center2GraphFullCount) := fastLookup 16 center2GraphFullPredBlocks i.val
instance center2GraphFullDecArc (a b : MixedNode (223*145) (223*145)) (q o : Nat) : Decidable (MixedArc center2Profile center2Profile a b q o) := inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ center2Profile.step a.2.1 q=b.2.1 ∧ center2Profile.step a.2.2 o=b.2.2))
def center2GraphFullReachCheck (i : Fin Center2GraphFullCount) : Prop := i.val=0 ∨ ((center2GraphFullParent i).1.val<i.val ∧ MixedArc center2Profile center2Profile (center2GraphFullNode (center2GraphFullParent i).1) (center2GraphFullNode i) (center2GraphFullParent i).2.1 (center2GraphFullParent i).2.2)
instance center2GraphFullDecReach (i : Fin Center2GraphFullCount) : Decidable (center2GraphFullReachCheck i) := inferInstanceAs (Decidable (i.val=0 ∨ ((center2GraphFullParent i).1.val<i.val ∧ MixedArc center2Profile center2Profile (center2GraphFullNode (center2GraphFullParent i).1) (center2GraphFullNode i) (center2GraphFullParent i).2.1 (center2GraphFullParent i).2.2)))
def center2GraphFullPredCheck (i : Fin Center2GraphFullCount) : Prop := center2GraphFullMarked i=true → center2GraphFullMarked (center2GraphFullPred i).1=true ∧ MixedArc center2Profile center2Profile (center2GraphFullNode (center2GraphFullPred i).1) (center2GraphFullNode i) (center2GraphFullPred i).2.1 (center2GraphFullPred i).2.2
instance center2GraphFullDecPred (i : Fin Center2GraphFullCount) : Decidable (center2GraphFullPredCheck i) := inferInstanceAs (Decidable (center2GraphFullMarked i=true → center2GraphFullMarked (center2GraphFullPred i).1=true ∧ MixedArc center2Profile center2Profile (center2GraphFullNode (center2GraphFullPred i).1) (center2GraphFullNode i) (center2GraphFullPred i).2.1 (center2GraphFullPred i).2.2))
theorem center2GraphFull_origin : center2GraphFullNode 0=mixedOrigin center2Profile center2Profile := by decide +kernel
#print axioms center2GraphFull_origin
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
