import Std

/-!
Local arithmetic for the actual majority-entry run-two quotient relay.
The original reversal/true-width adapter and arbitrary reflected-gap
composition are proved in the accompanying paper note only.
Pending independent strict Lean 4.19 and official kernel replay.
-/
namespace BinaryMajorityRunTwo

set_option autoImplicit false

/-- Signed decimal normalization of a raw quotient coefficient list.
Returns low-first digit list, outgoing carry after each digit, final carry. -/
def normTape (b : Int) : List Int → List Int × List Int × Int
  | [] => ([],[],b)
  | x :: xs =>
    let s := x+b
    let c := s/10
    let z := normTape c xs
    (s%10 :: z.1,c :: z.2.1,z.2.2)

theorem activeGap :
    normTape 0 [-5,5,14,4] = ([5,4,4,5],[-1,0,1,0],0) := by
  decide

theorem zeroTail (k : Nat) :
    normTape 0 (List.replicate k 0 ++ [14,4]) =
      (List.replicate k 0 ++ [4,5],List.replicate k 0 ++ [1,0],0) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp [List.replicate_succ, normTape, ih]

/-- An inactive gap contains at least one zero between its sevens. -/
theorem inactiveGap (k : Nat) :
    normTape 0 (4 :: 14 :: 0 :: (List.replicate k 0 ++ [14,4])) =
      (4 :: 4 :: 1 :: (List.replicate k 0 ++ [4,5]),
       0 :: 1 :: 0 :: (List.replicate k 0 ++ [1,0]),0) := by
  change
    (4 :: 4 :: 1 :: (normTape 0 (List.replicate k 0 ++ [14,4])).1,
     0 :: 1 :: 0 :: (normTape 0 (List.replicate k 0 ++ [14,4])).2.1,
     (normTape 0 (List.replicate k 0 ++ [14,4])).2.2) = _
  rw [zeroTail]

/-- Exact start digit on the second (flat) quotient relay. -/
theorem secondStartDigit (a p : Int)
    (ha : 0 ≤ a ∧ a ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) :
    0 ≤ 8+a-8*p ∧ 8+a-8*p ≤ 9 := by
  omega

theorem ordinaryRawNoCarry (r : Int) (hr : 0 ≤ r ∧ r ≤ 9) :
    (r+0)/10 = 0 := by
  omega

/-- Outer long-one-run: the first signed borrow and high-run reset. -/
theorem outerThreeLow :
    normTape 0 [12,-5] = ([2,6],[1,-1],-1) := by
  decide

theorem highRunEntrance (b k : Int)
    (hb : -1 ≤ b ∧ b ≤ 1) (hk : 0 ≤ k ∧ k ≤ 1) :
    (4-9*k+b)/10 ≤ 0 ∧ -1 ≤ (4-9*k+b)/10 := by
  omega

theorem highNineReset (b : Int) (hb : -1 ≤ b ∧ b ≤ 0) :
    (9+b)/10 = 0 := by
  omega

/-- The next forced flat loses T_1 at the exact reflected endpoints. -/
theorem thirdFlatNegative (b : Int) (hb : -1 ≤ b ∧ b ≤ 1) :
    ((-3 : Int)/10) + (5+b)/10 = -1 := by
  omega

#print axioms activeGap
#print axioms zeroTail
#print axioms inactiveGap
#print axioms secondStartDigit
#print axioms ordinaryRawNoCarry
#print axioms outerThreeLow
#print axioms highRunEntrance
#print axioms highNineReset
#print axioms thirdFlatNegative

end BinaryMajorityRunTwo
