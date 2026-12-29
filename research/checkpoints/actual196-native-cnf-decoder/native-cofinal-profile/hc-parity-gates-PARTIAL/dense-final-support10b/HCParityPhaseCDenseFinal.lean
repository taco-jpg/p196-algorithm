import HCPhaseCArcAll
import HCPhaseCReachAll
import HCPhaseCDenseAll
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hc_phaseC_full_dense (k : Fin HCPhaseCDenseCount) :
    MixedParityDense hcProfile center2Profile (hcPhaseCNode (hcPhaseCDensePoint k).1) (hcPhaseCDensePoint k).2 :=
  phase_dense_checked (hcPhaseCTable hcPhaseC_arc_all)
    (phaseReachOfRaw hcGraphCCert hcPhaseCNewNode hcPhaseCNewArc hcPhaseC_arc_all
      hcPhaseCReachPoint hcPhaseCReachParent hcPhaseC_reach_all)
    (phaseDenseOfRaw hcGraphCCert hcPhaseCNewNode hcPhaseCNewArc hcPhaseC_arc_all
      hcPhaseCReachPoint hcPhaseCReachParent hcPhaseC_reach_all
      hcPhaseCDensePoint hcPhaseCDenseAnchor hcPhaseCDenseParent hcPhaseC_dense_all) k
#print axioms hc_phaseC_full_dense
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
