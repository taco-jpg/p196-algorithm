import HCPhaseCArcData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def hcPhaseCMetaSamples : List (PhasePoint HCPhaseCNodeCount × PhasePoint HCPhaseCNodeCount × HCPhaseCRef × Nat × Nat) := [
((421,0),(1534,1),.oldPred 1534,911,2211),
((66,1),(681,0),.oldPred 681,786,2212),
((66,0),(681,1),.oldPred 681,785,2213),
((408,1),(1539,0),.oldPred 1539,942,2214),
((408,0),(1539,1),.oldPred 1539,947,2215),
((250,1),(683,0),.oldPred 683,946,2216),
((250,0),(683,1),.oldPred 683,941,2217),
((64,1),(171,0),.oldPred 171,761,2218),
((64,0),(171,1),.oldPred 171,760,2219),
((65,1),(688,0),.oldPred 688,764,2220),
((65,0),(688,1),.oldPred 688,763,2221),
((80,1),(172,0),.oldPred 172,765,2222)
]
def hcPhaseCMetaCheck (x : PhasePoint HCPhaseCNodeCount × PhasePoint HCPhaseCNodeCount × HCPhaseCRef × Nat × Nat) : Prop :=
  x.2.2.2.1<x.2.2.2.2 ∧ phaseReuseValid hcGraphCCert x.2.2.1=true ∧
    (phaseReuseArc hcGraphCCert hcPhaseCNewArc x.2.2.1).src=x.1.1 ∧
    (phaseReuseArc hcGraphCCert hcPhaseCNewArc x.2.2.1).dst=x.2.1.1 ∧ x.2.1.2=gapFlip x.1.2
instance (x : PhasePoint HCPhaseCNodeCount × PhasePoint HCPhaseCNodeCount × HCPhaseCRef × Nat × Nat) : Decidable (hcPhaseCMetaCheck x) := by
  unfold hcPhaseCMetaCheck
  infer_instance
theorem hcPhaseC_meta_benchmark : ∀ x∈hcPhaseCMetaSamples, hcPhaseCMetaCheck x := by decide +kernel
#print axioms hcPhaseC_meta_benchmark
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
