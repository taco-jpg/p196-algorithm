import HCPhaseHArcAll
import HCPhaseHReachAll
import HCPhaseHDenseAll
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hc_phaseH_full_dense (k : Fin HCPhaseHDenseCount) :
    MixedParityDense hcProfile fullProfile (hcPhaseHNode (hcPhaseHDensePoint k).1) (hcPhaseHDensePoint k).2 :=
  phase_dense_checked (hcPhaseHTable hcPhaseH_arc_all)
    (phaseReachOfRaw hcGraphHCert hcPhaseHNewNode hcPhaseHNewArc hcPhaseH_arc_all
      hcPhaseHReachPoint hcPhaseHReachParent hcPhaseH_reach_all)
    (phaseDenseOfRaw hcGraphHCert hcPhaseHNewNode hcPhaseHNewArc hcPhaseH_arc_all
      hcPhaseHReachPoint hcPhaseHReachParent hcPhaseH_reach_all
      hcPhaseHDensePoint hcPhaseHDenseAnchor hcPhaseHDenseParent hcPhaseH_dense_all) k
#print axioms hc_phaseH_full_dense
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
