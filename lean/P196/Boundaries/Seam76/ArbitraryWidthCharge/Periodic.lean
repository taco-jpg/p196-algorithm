import P196.Boundaries.Seam76.ArbitraryWidthCharge.Data

namespace N76LiteralBridge.AlternatingCharge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior PaperMod11
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem row_transition_table : ∀ t : Fin 76, ∀ p : Fin 2,
    (coefficient t*residue t p+frameOffset t p)%11=residue (t+1) p := by decide

theorem residue_mod_table : ∀ t : Fin 76, ∀ p : Fin 2,
    residue t p%11=residue t p := by decide

theorem row_transition (t p : Nat) :
    (coefficient t*residue t p+frameOffset t p)%11=residue (t+1) p := by
  have hh := row_transition_table ⟨t%76,Nat.mod_lt _ (by decide)⟩
    ⟨p%2,Nat.mod_lt _ (by decide)⟩
  have hm : (t%76+1)%76=(t+1)%76 := by omega
  simpa only [coefficient,frameOffset,residue,Nat.mod_mod,hm] using hh

theorem residue_mod (t p : Nat) : residue t p%11=residue t p := by
  have hh := residue_mod_table ⟨t%76,Nat.mod_lt _ (by decide)⟩
    ⟨p%2,Nat.mod_lt _ (by decide)⟩
  simpa only [residue,Nat.mod_mod] using hh


end N76LiteralBridge.AlternatingCharge
