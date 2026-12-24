import P196.Boundaries.Scalar240.FifthColumn.FifthRankData
namespace W20ScalarT240
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 256000000
set_option Elab.async false
theorem rankProbeMoving : ∀ w : Fin 19, fifthNodeOK 0 (19*1448+w.val)=true := by decide +kernel
#print axioms rankProbeMoving
theorem rankProbeStationary : ∀ w : Fin 19, fifthNodeOK 2 (19*1985+w.val)=true := by decide +kernel
#print axioms rankProbeStationary
end W20ScalarT240
