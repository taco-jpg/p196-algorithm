import P196.NeutralNineOddAbsorption.Route

/-! Original left-crop carry compatibility.  This checks only the already
published literal exterior table; it is not a cap or state-space census. -/
namespace NeutralNineBoundaryClock

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def nextLow (t : Nat) : Nat := (tableFrame ((t+1)%76)).lowIn

private theorem target_prefix_table : ∀ t : Fin 76,
    exitCarry (tableFrame t.val).targetLeft
      (tableFrame ((t.val+1)%76)).lowIn =
      (tableFrame ((t.val+1)%76)).lowIn := by
  decide +kernel

/-- The literal removed left coefficient, when present, preserves the
next physical low inlet.  In particular the final75-to0 frame is kept. -/
theorem target_prefix_carry (t : Nat) :
    exitCarry (tableFrame (t%76)).targetLeft (nextLow t)=nextLow t := by
  have h := target_prefix_table ⟨t%76,Nat.mod_lt _ (by decide)⟩
  simpa only [nextLow,Nat.mod_add_mod] using h

theorem nextLow_bound (t : Nat) : nextLow t≤1 :=
  (N76UniformCapGluing.table_shape ((t+1)%76) (Nat.mod_lt _ (by decide))).lowIn

/-- Normalizing the complete physical target computes the next free-cap
carry even if the free target is entirely nine.  No non-saturation premise
is introduced when removing the original moving crop. -/
theorem target_carry (t : Nat) (P : List Nat)
    (hc : leftCarry P (t+1)≤1) :
    exitCarry (targetWord t P) (nextLow t)=leftCarry P (t+1) := by
  rw [targetWord,exit_append,exit_append,target_prefix_carry]
  change exitCarry (List.replicate (tableFrame (t%76)).targetRight.length 9)
    (leftCarry P (t+1))=leftCarry P (t+1)
  exact nine_exit _ _ hc

#print axioms target_prefix_carry
#print axioms target_carry
end NeutralNineBoundaryClock
