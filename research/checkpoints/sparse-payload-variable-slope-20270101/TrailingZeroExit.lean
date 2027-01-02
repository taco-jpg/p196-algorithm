import Std

/-!
Uncompiled Lean 4.19 arithmetic core of trailing-zero-exit.md.
This does not yet connect the positional digit and cyclic carry hypotheses
to Lychrel196.step. No existence claim or kernel validation.
-/
namespace TrailingZeroExit

theorem periodTwoCollapse (a b q : Nat)
    (ha : q + b = 10 * a) (hb : q + a = 10 * b) :
    a = b := by omega

theorem stockBoundaryImpossible (c0 c1 kHi kLo : Nat)
    (hc : 0 < c0) (hk : 0 < kHi + kLo)
    (h17 : 17 + c0 + kHi = 18)
    (h18 : 18 + c1 + kLo = 18) : False := by omega

theorem oneBorrowRank (f e v : Nat)
    (he : f < e) (hv0 : 0 < v) (hv4 : v ≤ 4)
    (hmass : e * v = 2 * f) : v = 1 ∧ e = 2 * f := by
  have hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv with h | h | h | h
  · subst v
    simp at hmass
    omega
  · subst v
    omega
  · subst v
    omega
  · subst v
    omega

theorem twoBorrowRank (f e v : Nat)
    (hf : 4 ≤ f) (he : f < e) (hv0 : 0 < v) (hv4 : v ≤ 4)
    (hmass : e * v = 2 * (f + 1)) :
    (v = 1 ∧ e = 2 * (f + 1)) ∨ (v = 2 ∧ e = f + 1) := by
  have hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv with h | h | h | h
  · subst v
    simp at hmass
    omega
  · subst v
    omega
  · subst v
    omega
  · subst v
    omega

theorem oneBorrowCenterImpossible (c0 : Nat)
    (hOuter : 1 + c0 = 9) (hCenter : 9 + c0 = 18) :
    False := by omega

end TrailingZeroExit
