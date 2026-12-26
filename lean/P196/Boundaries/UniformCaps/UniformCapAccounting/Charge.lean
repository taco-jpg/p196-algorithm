import P196.Boundaries.UniformCaps.UniformCapGluing.Core
import P196.DigitCarry.Charges.FoldedWordsMod11.Words

/-!
Exact modulo-eleven charge of the synthetic uniform right cap.  The generic
normalization charge theorem is imported from Agent2Exterior; the new content
is its boundary-sensitive specialization to the actual returning cap.
-/
namespace N76UniformCapAccounting

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem exterior_normalize_eq (Q : List Nat) (c : Nat) :
    Agent2Exterior.normalize Q c = (digits Q c, exitCarry Q c) := by
  induction Q generalizing c with
  | nil => rfl
  | cons x Q ih => simp only [Agent2Exterior.normalize,digits,exitCarry,ih]

theorem digits_charge (Q : List Nat) (c : Nat) :
    (alternatingSum (digits Q c) + paritySign Q.length * (exitCarry Q c:Int)) % 11 =
      (alternatingSum Q + (c:Int)) % 11 := by
  simpa only [exterior_normalize_eq] using normalize_alternating_mod11 Q c

/-- Both actual outgoing carries and both physical inlet values remain in the
raw-window charge.  No supplied carry field or omitted border is used. -/
theorem window_charge (Q L H R : List Nat) (li hi : Nat)
    (hlen : L.length = H.length + R.length) :
    alternatingSum (window Q li hi L H R) % 11 =
      ((1 + paritySign H.length) * alternatingSum Q + (li:Int) -
        paritySign Q.length * (exitCarry Q li:Int) +
        paritySign H.length * ((exitCarry Q.reverse hi:Int) -
          paritySign Q.length * (hi:Int)) +
        paritySign Q.length * alternatingSum L + alternatingSum H +
        paritySign (H.length + Q.length) * alternatingSum R) % 11 := by
  have hl := digits_charge Q li
  have hh := digits_charge Q.reverse hi
  have hlen' : (digits Q li ++ L).length =
      (H ++ ((digits Q.reverse hi).reverse ++ R)).length := by
    simp only [List.length_append,List.length_reverse,digits_length]
    omega
  unfold window
  rw [alternatingSum_zip_add _ _ hlen']
  simp only [alternatingSum_append,List.length_append,List.length_reverse,
    digits_length,alternatingSum_reverse,paritySign_add] at *
  rcases paritySign_cases Q.length with hs | hs <;>
    rcases paritySign_cases H.length with ht | ht <;>
    simp only [hs,ht,Int.one_mul,Int.neg_mul,Int.neg_neg,Int.mul_neg,
      Int.mul_one,Int.add_zero,Int.zero_mul] at * <;> omega

def uniformValue (t r : Nat) : Nat := [2,4,8,16,14,10].getD ((t+r)%6) 2
def uniformCarry (t r : Nat) : Nat := if 9 < uniformValue t r then 1 else 0
def uniformDigit (t r : Nat) : Nat := uniformValue t r - 9*uniformCarry t r

def rightCapStep (t r : Nat) (Q Z : List Nat) : Prop :=
  Accept (rightFrame (tableFrame (t%76)) (uniformCarry t r)
      (uniformDigit t r) (uniformValue (t+1) r))
    ([uniformValue t r,uniformValue t r] ++ Q)
    ([uniformValue (t+1) r,uniformValue (t+1) r] ++ Z)

#print axioms exterior_normalize_eq
#print axioms digits_charge
#print axioms window_charge

end N76UniformCapAccounting
