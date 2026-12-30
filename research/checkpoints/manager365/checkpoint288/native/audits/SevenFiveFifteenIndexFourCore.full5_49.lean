import P196.Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore

open Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore

set_option autoImplicit false
set_option Elab.async false

example
    (t2 t3 zT bT2 bT3 : Nat) (t s r p w : Nat)
    (sigma cT cS cR cP cW : Nat) (bT bP bW dT dS dR dP dW : Nat)  :
    Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.IndexFourSystem t2 t3 zT bT2 bT3 t s r p w sigma cT cS cR cP cW bT bP bW dT dS dR dP dW ↔
      (t ≤ 18 ∧ s ≤ 18 ∧ r ≤ 18 ∧ p ≤ 18 ∧ w ≤ 18 ∧
    zT ≤ 1 ∧ bT2 ≤ 1 ∧ bT3 ≤ 1 ∧ sigma ≤ 1 ∧
    cT ≤ 1 ∧ cS ≤ 1 ∧ cR ≤ 1 ∧ cP ≤ 1 ∧ cW ≤ 1 ∧
    bT ≤ 1 ∧ bP ≤ 1 ∧ bW ≤ 1 ∧
    dT ≤ 1 ∧ dS ≤ 1 ∧ dR ≤ 1 ∧ dP ≤ 1 ∧ dW ≤ 1 ∧
    sigma = (t3 + zT) / 10 ∧ bT3 = (t3 + bT) / 10 ∧
    8 + 10 * (sigma + bT2) = t3 + t2 + zT + bT3 ∧
    ((t2 = 8 ∧ t3 = 0 ∧ zT = 0 ∧ sigma = 0 ∧ bT2 = 0 ∧ bT3 = 0) ∨
      (t2 = 17 ∧ t3 = 0 ∧ zT = 1 ∧ sigma = 0 ∧ bT2 = 1 ∧ bT3 = 0) ∨
      (t2 = 17 ∧ t3 = 9 ∧ zT = 1 ∧ sigma = 1 ∧ bT2 = 1 ∧ bT3 = 1 ∧ bT = 1)) ∧
    cT = (t + sigma) / 10 ∧ cS = s / 10 ∧
    cR = (r + 1) / 10 ∧ cP = (p + 1) / 10 ∧ cW = (w + 1) / 10 ∧
    bT = (t + dT) / 10 ∧ 1 = (s + dS) / 10 ∧
    1 = (r + dR) / 10 ∧ bP = (p + dP) / 10 ∧ bW = (w + dW) / 10 ∧
    s + 10 * (cT + bT3) = t + t3 + sigma + bT ∧
    r + 10 * (cS + 1) = 2 * s + dS ∧
    p + 10 * (cR + 1) = 2 * r + 1 + dR ∧
    w + 10 * (cP + 1) = p + 19 + bP) := Iff.rfl

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.IndexFourSystem

example
    (t2 t3 zT bT2 bT3 : Nat) (t s r p w : Nat)
    (sigma cT cS cR cP cW : Nat) (bT bP bW dT dS dR dP dW : Nat)
    (h : IndexFourSystem t2 t3 zT bT2 bT3 t s r p w sigma cT cS cR cP cW bT bP bW dT dS dR dP dW) :
    s = 9 ∧ r = 9 ∧ p = 0 ∧ w = 9 ∧
      cS = 0 ∧ cR = 1 ∧ cP = 0 ∧ cW = 1 ∧
      dS = 1 ∧ dR = 1 ∧ bP = 0 ∧ bW = dW ∧
      ((t = 9 ∧ sigma = 0 ∧ cT = 0 ∧ bT = 0 ∧ dT = 0) ∨
        (t = 18 ∧ cT = 1 ∧ bT = 1)) := by
  exact Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.index_four_system_restriction t2 t3 zT bT2 bT3 t s r p w sigma cT cS cR cP cW bT bP bW dT dS dR dP dW h

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.index_four_system_restriction

example :
    IndexFourSystem 8 0 0 0 0 9 9 9 0 9 0 0 0 1 0 1 0 0 0 0 1 1 0 0 := by
  exact Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.first_fork_index_four_feasible

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.first_fork_index_four_feasible

example :
    IndexFourSystem 17 0 1 1 0 9 9 9 0 9 0 0 0 1 0 1 0 0 0 0 1 1 0 0 := by
  exact Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.second_fork_index_four_feasible

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.second_fork_index_four_feasible

example :
    IndexFourSystem 17 9 1 1 1 18 9 9 0 9 1 1 0 1 0 1 1 0 0 0 1 1 0 0 := by
  exact Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.third_fork_index_four_feasible

#print axioms Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore.third_fork_index_four_feasible
