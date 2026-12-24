import P196.UniformCapLeftTailDynamics.LeftForwardCheck

/-! One exact width-eight subfamily, using the complete physical checker. -/
namespace UniformCapLeftTailDynamics.ClosingEightCertificates
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge Agent2Exterior
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem closing8_head18_n18_checked : ∀ y z : Fin 19,
    alternatingSum [18,y.val,z.val,18,0,6,6,2]%11=1 →
    leftSurvivesB 0 0 [18,y.val,z.val,18,0,6,6,2] 11=false := by
  decide +kernel

#print axioms closing8_head18_n18_checked
end UniformCapLeftTailDynamics.ClosingEightCertificates
