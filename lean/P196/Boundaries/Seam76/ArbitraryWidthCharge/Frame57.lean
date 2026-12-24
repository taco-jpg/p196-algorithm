import P196.Boundaries.Seam76.ArbitraryWidthCharge.Data

namespace N76LiteralBridge.AlternatingCharge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior PaperMod11
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fields_57 : ∀ k : Fin 19,
    TableFields ⟨k.val+57,by have hk := k.isLt; omega⟩ := by decide
#print axioms fields_57

end N76LiteralBridge.AlternatingCharge
