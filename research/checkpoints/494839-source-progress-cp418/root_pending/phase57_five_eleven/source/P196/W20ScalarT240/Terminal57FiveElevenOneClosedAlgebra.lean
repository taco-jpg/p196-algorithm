import P196.W20ScalarT240.Terminal57FiveFourteenNineClosedAlgebra

namespace W20ScalarT240.Terminal57FiveElevenOneClosed
open Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The same shifted54 sixth-column image forces the exact dual-trap
entry; the deeper high cut is derived rather than identified with cut5. -/
theorem incoming_one (j : Fin 3) (x p y a : Nat)
    (hx : x≤18) (hp : p≤18) (hy : y≤18) (ha : a≤1)
    (fourth : (image55 j x p y a).getD 3 0=14)
    (fifth : (image55 j x p y a).getD 4 0=10)
    (sixth : (image55 j x p y a).getD 5 0=1) :
    p=11 ∧ y=9 ∧ a=0 := by
  have bounds := incoming_fifth_bounds j x p y a 10 hx hp hy ha
    (Or.inr rfl) fourth fifth
  have pvalues : p=2 ∨ p=11 := by
    simpa only [Nat.reduceSub,Nat.reduceAdd] using bounds.2.1
  have hL : low3 j≤1 := by
    rcases low3_bound j with h | h <;> omega
  have hC : (y+a)/10≤1 := by omega
  have hR : (x+low3 j)/10≤1 := by omega
  have coords := image55_coordinates j x p y a
  have expression := coords.2.2.symm.trans sixth
  rcases pvalues with p2 | p11
  · have reflected : (p+(y+a)/10)%10=2+(y+a)/10 := by omega
    rw [reflected] at expression
    omega
  · have low5 : (p+(x+low3 j)/10)/10=1 := by omega
    have reflected : (p+(y+a)/10)%10=1+(y+a)/10 := by omega
    rw [low5,reflected] at expression
    have zero : (y+a)/10=0 := by omega
    have y9 : y=9 := by omega
    have a0 : a=0 := by omega
    exact ⟨p11,y9,a0⟩

#print axioms incoming_one
end W20ScalarT240.Terminal57FiveElevenOneClosed
