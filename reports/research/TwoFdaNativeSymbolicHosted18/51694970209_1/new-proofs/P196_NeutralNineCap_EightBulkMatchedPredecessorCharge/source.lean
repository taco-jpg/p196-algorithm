import P196.NeutralNineCap.EightBulkFifteenPredecessors
import P196.NeutralNineCap.EightBulkCorrelatedPredecessors
import P196.NeutralNineCap.EightBulkRootCharge
import P196.PaperMod11.Words

/-! Closing charge excludes matched bulk-copy tails in four surviving
root branches. The predecessor theorems retain the original physical
return; whole bulk copies are assumed only in these explicit consumers. -/
namespace NeutralNineCap.EightBulkMatchedPredecessorCharge

open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

/-- The actual root15 predecessor is2 or11, whereas the true odd-root
closing charge of this matched-copy family requires residue3 modulo11. -/
theorem no_returning_copies_fifteen_tail (k n : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (a : Nat) (hroot : R 0=copies (word 0) n++[a,15,9,0,1,1,4]) : False := by
  have ha := (EightBulkFifteenPredecessors.returning_cap_fifteen_corridor
    k R hk h (copies (word 0) n) a hroot).1
  have hp : paritySign (copies (word 0) n).length=1 :=
    sign_copies_even (word 0) (by decide) n
  have hparity : paritySign (R 0).length= -1 := by
    rw [hroot,List.length_append,paritySign_add,hp]
    rfl
  have hA : alternatingSum (word 0)= -22 := by decide
  have hcopies : alternatingSum (copies (word 0) n)=(n:Int)*(-22) := by
    simpa only [hA] using alternating_copies_even (word 0) (by decide) n
  have hcharge := EightBulkRootCharge.returning_right_cap_root_charge k R hk h
  rw [hparity,hroot,alternatingSum_append,hcopies,hp] at hcharge
  simp only [alternatingSum,Int.one_mul,Int.sub_zero] at hcharge
  rcases ha with ha|ha
  · rw [ha] at hcharge
    omega
  · rw [ha] at hcharge
    omega

/-- The correlated root10, root11 and root16 predecessor pairs are all
incompatible with the closing charge of an arbitrary number of bulk copies. -/
theorem no_returning_copies_correlated_tail
    (k n : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (a b : Nat) (hb : b=10 ∨ b=11 ∨ b=16)
    (hroot : R 0=copies (word 0) n++[a,b,9,0,1,1,4]) : False := by
  have ho := EightBulkCorrelatedPredecessors.returning_cap_correlated_predecessors
    k R hk h (copies (word 0) n) a b hroot
  have hp : paritySign (copies (word 0) n).length=1 :=
    sign_copies_even (word 0) (by decide) n
  have hparity : paritySign (R 0).length= -1 := by
    rw [hroot,List.length_append,paritySign_add,hp]
    rfl
  have hA : alternatingSum (word 0)= -22 := by decide
  have hcopies : alternatingSum (copies (word 0) n)=(n:Int)*(-22) := by
    simpa only [hA] using alternating_copies_even (word 0) (by decide) n
  have hcharge := EightBulkRootCharge.returning_right_cap_root_charge k R hk h
  rw [hparity,hroot,alternatingSum_append,hcopies,hp] at hcharge
  simp only [alternatingSum,Int.one_mul,Int.sub_zero] at hcharge
  rcases hb with hb|hb|hb
  · rcases ho.2.1 hb with ha|ha
    · rw [hb,ha] at hcharge
      omega
    · rw [hb,ha] at hcharge
      omega
  · rcases ho.2.2.1 hb with ha|ha
    · rw [hb,ha] at hcharge
      omega
    · rw [hb,ha] at hcharge
      omega
  · rcases ho.2.2.2 hb with ha|ha
    · rw [hb,ha] at hcharge
      omega
    · rw [hb,ha] at hcharge
      omega

#print axioms no_returning_copies_fifteen_tail
#print axioms no_returning_copies_correlated_tail
end NeutralNineCap.EightBulkMatchedPredecessorCharge
