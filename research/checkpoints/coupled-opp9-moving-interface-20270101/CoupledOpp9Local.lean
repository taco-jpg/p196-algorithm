import Std
/-! UNCOMPILED draft. Local arithmetic only; no existence endpoint.
    To check: lean CoupledOpp9Local.lean with Lean 4.19.0. -/
namespace CoupledOpp9Local
def carry (q c : Int) : Int := if q + c ≥ 10 then 1 else 0
def scan (c : Int) : List Int → List Int
  | [] => [c]
  | q :: qs => c :: scan (carry q c) qs
def F (q : List Int) (a b : Int) : List Int :=
  let A := scan a q
  let B := (scan b q.reverse).reverse
  (List.range q.length).map fun i =>
    2 * q.getD i 0 + A.getD i 0 + B.getD (i+1) 0 -
      10 * (A.getD (i+1) 0 + B.getD i 0)
def G (q : List Int) (a b : Int) : List Int :=
  let A := scan a q
  let B := (scan b q.reverse).reverse
  (List.range (q.length - 1)).map fun j =>
    let i := j + 1
    q.getD i 0 + q.getD (i-1) 0 + A.getD i 0 + B.getD i 0 -
      10 * (A.getD (i+1) 0 + B.getD (i-1) 0)
def W : List Int := [0,16,5,8,3,11,14]
def H : List Int := [10,7,12,13,11,5,7,4]
def V : List Int := [4,7,15,10,13,2,18]
def J : List Int := [14,11,13,7,5,6,11,8]
theorem stationary_g : G ([9] ++ W ++ [9]) 1 0 = H := by decide
theorem stationary_f : F H 0 1 = W ++ [9] := by decide
theorem reversed_g : G ([9] ++ W.reverse ++ [9]) 0 1 = H.reverse := by decide
theorem reversed_f : F H.reverse 1 0 = [9] ++ W.reverse := by decide
theorem moving_g : G ([9] ++ V ++ [9]) 1 0 = J := by decide
theorem moving_f : F J 0 1 = [9] ++ V := by decide
theorem f_absorption (q a b s : Int)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hs : (0 ≤ q ∧ q ≤ 8 ∧ s = 0) ∨ (10 ≤ q ∧ q ≤ 18 ∧ s = 1))
    (h : 2*q+a+b-20*s = 9) : q = 4+10*s ∧ a+b = 1 := by
  omega
theorem double_absorb (s a b q e : Int)
    (hs : 0 ≤ s ∧ s ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (hq : 0 ≤ q ∧ q ≤ 18)
    (he : 0 ≤ e ∧ e ≤ 9) (heq : e = q+s-10*b)
    (hsum : 4+a+e = 14-10*s) : q = 9 ∧ a = 1-s ∧ b = s := by
  omega
#print axioms stationary_g
#print axioms stationary_f
#print axioms moving_g
#print axioms moving_f
#print axioms f_absorption
#print axioms double_absorb
end CoupledOpp9Local
