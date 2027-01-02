import Lean

/- Uncompiled arithmetic core of the joint quotient residue/charge theorem.
   The finite digit placement, modular group surjectivity, and original
   numeric bridge are given in the paper proof, not kernel-checked here. -/
namespace JointQuotientCharge

theorem leadingCarry (a b c out : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hout : 0 ≤ out ∧ out ≤ 1)
    (hTop : a + out = 1)
    (hZero : a + b + c = 10*out) : out = 1 := by
  omega

theorem zeroBandPropagates (a b d cin mid : Int)
    (ha : 0 ≤ a ∧ a ≤ 9) (hb : 0 ≤ b ∧ b ≤ 9)
    (hd : 0 ≤ d) (hc : 0 ≤ cin)
    (hm : 0 ≤ mid ∧ mid ≤ 1)
    (hLower : b + d + cin = 10*mid)
    (hUpper : a + b + mid = 10) : mid = 1 := by
  omega

theorem isolatedTen (a : Int) (h : a = 10) :
    a / 10 = 1 ∧ a % 10 = 0 ∧ (0 + a / 10) / 10 = 0 := by
  omega

theorem generatorDeterminant (v w : Int) (h : w = 10*v) :
    v - 10*w = -99*v := by
  omega

theorem generatorSolve (x y alpha beta w v : Int)
    (hx : x = alpha + 10*beta)
    (hy : y - w*x = (v - 10*w)*beta) :
    y = w*alpha + v*beta := by
  calc
    y = w*x + (v - 10*w)*beta := by omega
    _ = w*alpha + v*beta := by
      rw [hx, Int.mul_add, Int.sub_mul, ← Int.mul_assoc]
      omega

end JointQuotientCharge
