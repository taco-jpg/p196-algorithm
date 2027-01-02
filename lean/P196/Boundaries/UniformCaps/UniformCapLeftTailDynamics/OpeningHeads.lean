import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningHeadsFour

namespace UniformCapOpeningHeads
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N228ReturningRootPairs N76LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The free root at each of the independent lap indices0,76,152 has one
of three heads whenever it is nonempty. The rotation remains arbitrary. -/
theorem returning_left_root_head (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (k : Fin 3) (a : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=a::T) : a=8 ∨ a=17 ∨ a=18 := by
  let W : Nat → List Nat := fun i => Q (76*k.val+i) ++
    [uniformValue (76*k.val+i) r,uniformValue (76*k.val+i) r]
  let c : Nat → Nat := fun i => uniformCarry (76*k.val+i) r
  let d : Nat → Nat := fun i => uniformDigit (76*k.val+i) r
  let v : Nat → Nat := fun i => uniformValue (76*k.val+i+1) r
  apply four_opening_head W c d v ?_ a
    (T++[uniformValue (76*k.val) r,uniformValue (76*k.val) r]) ?_ ?_
  · intro i hi
    dsimp only [c,uniformCarry]
    split <;> omega
  · simp only [W,Nat.add_zero,hroot,List.cons_append]
  · intro i hi
    have hk := k.isLt
    have ht : 76*k.val+i<228 := by omega
    have hn : 76*k.val+i+1<228 := by omega
    have hf : (76*k.val+i)%76=i := by omega
    have he := h (76*k.val+i) ht
    unfold leftCapStep at he
    rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hn,hf] at he
    simpa only [W,c,d,v,Nat.add_assoc] using he

#print axioms four_opening_head
#print axioms returning_left_root_head
end UniformCapOpeningHeads
