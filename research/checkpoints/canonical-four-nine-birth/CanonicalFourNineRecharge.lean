import CanonicalFourNineBirth
import MultiwallVariableRecharge
namespace Fusion196.CanonicalFourNineBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true
open Fusion196.MultiwallVariableRecharge
theorem entry_path(a b c d:Nat):
    SafePath 18 (row 0 a b c d) (Fusion196.MultiwallTimerData.seed (21+a) (13+b) (21+c) (7+d)):=by
  have h:=of_family (fun t=>row t a b c d) 5
    (fun t ht=>clocked t a b c d ht)
    (fun t ht=>all_high t a b c d ht)
  have h2:=of_family (fun t=>Fusion196.MultiwallTimerData.thickRow (11+t) a b c d) 13
    (fun t ht=>Fusion196.MultiwallTimerData.thick_step (11+t) a b c d (by omega))
    (fun t ht=>Fusion196.MultiwallTimerData.thick_safe_row (11+t) a b c d (by omega))
  dsimp only at h h2
  rw [canonical_target] at h
  change SafePath 13 (Fusion196.MultiwallTimerData.thickRow 11 a b c d)
    (Fusion196.MultiwallTimerData.thickRow 24 a b c d) at h2
  rw [Fusion196.MultiwallTimerData.thick_exit] at h2
  exact append h h2
theorem four_nine_recharge(k a c:Nat):
    SafePath (24*k+205) (row 0 a (6*k) c (3*k))
      ⟨Fusion196.MultiwallRecharge.A139++List.replicate (a+6*k+54) 18++
        Fusion196.MultiwallRecharge.M139++List.replicate (c+6*k+56) 0++
        Fusion196.MultiwallRecharge.S139,some 2⟩:=by
  have h:=entry_path a (6*k) c (3*k)
  have h2:=variable_recharge k (a+6) (c+6)
  rw [show 15+(a+6)=21+a by omega,show 15+(c+6)=21+c by omega,
    show 6*k+13=13+6*k by omega,show 3*k+7=7+3*k by omega] at h2
  rw [show a+6+6*k+48=a+6*k+54 by omega,show c+6+6*k+50=c+6*k+56 by omega] at h2
  have hh:=append h h2
  rw [show 18+(24*k+187)=24*k+205 by omega] at hh
  exact hh
#print axioms entry_path
#print axioms four_nine_recharge
end Fusion196.CanonicalFourNineBirth
