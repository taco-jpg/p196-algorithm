import HCPhaseHArcData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def hcPhaseHMetaSamples : List (PhasePoint HCPhaseHNodeCount × PhasePoint HCPhaseHNodeCount × HCPhaseHRef × Nat × Nat) := [
((843,1),(716,0),.newArc 659,575,1871),
((87,0),(716,1),.oldPred 716,578,1872),
((555,1),(1384,0),.oldPred 1384,1161,1873),
((555,0),(1384,1),.oldPred 1384,1160,1874),
((519,1),(709,0),.newArc 223,808,1875),
((111,0),(709,1),.oldPred 709,805,1876),
((1767,1),(710,0),.newArc 232,1076,1877),
((107,0),(710,1),.oldPred 710,965,1878),
((1251,1),(1797,0),.oldPred 1797,927,1879),
((1251,0),(1797,1),.oldPred 1797,924,1880),
((435,1),(1387,0),.oldPred 1387,645,1881),
((435,0),(1387,1),.oldPred 1387,644,1882)
]
def hcPhaseHMetaCheck (x : PhasePoint HCPhaseHNodeCount × PhasePoint HCPhaseHNodeCount × HCPhaseHRef × Nat × Nat) : Prop :=
  x.2.2.2.1<x.2.2.2.2 ∧ phaseReuseValid hcGraphHCert x.2.2.1=true ∧
    (phaseReuseArc hcGraphHCert hcPhaseHNewArc x.2.2.1).src=x.1.1 ∧
    (phaseReuseArc hcGraphHCert hcPhaseHNewArc x.2.2.1).dst=x.2.1.1 ∧ x.2.1.2=gapFlip x.1.2
instance (x : PhasePoint HCPhaseHNodeCount × PhasePoint HCPhaseHNodeCount × HCPhaseHRef × Nat × Nat) : Decidable (hcPhaseHMetaCheck x) := by
  unfold hcPhaseHMetaCheck
  infer_instance
theorem hcPhaseH_meta_benchmark : ∀ x∈hcPhaseHMetaSamples, hcPhaseHMetaCheck x := by decide +kernel
#print axioms hcPhaseH_meta_benchmark
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
