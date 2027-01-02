import Lean

namespace Run27EvenCenter

def charge (p a b : Int) : Int := p - 10*a + b

-- Five consecutive G transitions, written as integer congruences.
theorem evenCenterCharge (A D P h t1 t2 t3 t4 k i j m n q : Int)
    (h1 : t1 + h = A + 11*i)
    (h2 : t2 + t1 = D + 11*j)
    (h3 : t3 + t2 = 7 + 11*m)
    (h4 : t4 + t3 = P-D + 11*n)
    (h5 : k + t4 = 14-A + 11*q) :
    k = 21-P-h+11*(i-j+m-n+q) := by
  omega

theorem oldPumpChargeMismatch (P k z : Int)
    (hp : P = 4 ∨ P = 13)
    (hk : k = 21-P+1+11*z) :
    k % 11 ≠ 0 ∧ k % 11 ≠ 1 ∧ k % 11 ≠ 2 ∧ k % 11 ≠ 10 := by
  omega

-- A general finite-state loop lemma, independent of word representation.
theorem pumpInvariant {α : Type} (f : α → α) (x : α)
    (hx : f x = x) : ∀ k : Nat, Nat.rec x (fun _ y => f y) k = x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => change f (Nat.rec x (fun _ y => f y) k) = x
                 rw [ih, hx]

#print axioms evenCenterCharge
#print axioms oldPumpChargeMismatch
#print axioms pumpInvariant

end Run27EvenCenter
