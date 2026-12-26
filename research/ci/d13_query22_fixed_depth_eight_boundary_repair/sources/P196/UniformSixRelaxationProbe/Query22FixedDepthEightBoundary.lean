import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! Conditional spatial obstruction for the literal Query22 depth-eight boundary.
No temporal periodicity, ninth-column assignment, or cyclic seam is assumed.
This excludes extension of a particular saved witness's boundary, not all
periodic strips with the original three observed columns. -/
namespace UniformSixRelaxationProbe.Query22FixedDepthEightBoundary

set_option autoImplicit false

theorem row4_forced (a l : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1)
    (hlo : 1 = (a+l)/10) (he : 2 = (9+1)%10+(a+0)%10) :
    a = 12 := by omega

theorem row6_forced (a l : Nat)
    (ha : a ≤ 18) (hl : l ≤ 1)
    (hlo : 0 = (a+l)/10) (he : 7 = (5+0)%10+(a+0)%10) :
    a = 2 := by omega

theorem row5_forced (a l : Nat)
    (_ha : a ≤ 18) (hl : l ≤ 1)
    (hlo : 0 = (a+l)/10)
    (ho : 2 = (a+l)%10+(a+0)%10) :
    a = 1 ∧ l = 0 := by
  constructor <;> omega

private theorem no_even_ninth_step (l x h : Nat)
    (hl : l ≤ 1) (he : 1 = (12+l)%10+(x+h)%10) :
    False := by omega

/-- Only rows4 through7 are used; no time-wrap premise or deeper boundary
condition is imposed. The four equations are precisely local scalar laws. -/
theorem no_extension (A L H : Nat → Nat → Nat)
    (ha4 : A 4 8 = 9) (ha5 : A 5 8 = 2)
    (ha6 : A 6 8 = 5) (ha7 : A 7 8 = 7)
    (hl4 : L 4 8 = 1) (hl5 : L 5 8 = 0) (hl6 : L 6 8 = 0)
    (hh4 : H 4 8 = 0) (hh5 : H 5 8 = 0) (hh6 : H 6 8 = 0)
    (ab : ∀ i : Nat, A i 9 ≤ 18)
    (lb : ∀ i : Nat, L i 9 ≤ 1)
    (low8 : ∀ i : Nat, L i 8 = (A i 9+L i 9)/10)
    (even8 : ∀ i : Nat, i%2 = 0 →
      A (i+1) 8 = (A i 8+L i 8)%10+(A i 9+H i 8)%10)
    (odd9 : ∀ i : Nat, i%2 = 1 →
      A (i+1) 9 = (A i 9+L i 9)%10+(A i 9+H i 8)%10)
    (even9 : ∀ i : Nat, i%2 = 0 →
      A (i+1) 9 = (A i 9+L i 9)%10+(A i 10+H i 9)%10) :
    False := by
  have e4 := even8 4 (by decide)
  change A 5 8 = (A 4 8+L 4 8)%10+(A 4 9+H 4 8)%10 at e4
  rw [ha5,ha4,hl4,hh4] at e4
  have l4 := low8 4
  rw [hl4] at l4
  have a4 := row4_forced (A 4 9) (L 4 9) (ab 4) (lb 4) l4 e4
  have e6 := even8 6 (by decide)
  change A 7 8 = (A 6 8+L 6 8)%10+(A 6 9+H 6 8)%10 at e6
  rw [ha7,ha6,hl6,hh6] at e6
  have l6 := low8 6
  rw [hl6] at l6
  have a6 := row6_forced (A 6 9) (L 6 9) (ab 6) (lb 6) l6 e6
  have o5 := odd9 5 (by decide)
  change A 6 9 = (A 5 9+L 5 9)%10+(A 5 9+H 5 8)%10 at o5
  rw [a6,hh5] at o5
  have l5 := low8 5
  rw [hl5] at l5
  have a5 := (row5_forced (A 5 9) (L 5 9) (ab 5) (lb 5) l5 o5).1
  have en := even9 4 (by decide)
  change A 5 9 = (A 4 9+L 4 9)%10+(A 4 10+H 4 9)%10 at en
  rw [a5,a4] at en
  exact no_even_ninth_step (L 4 9) (A 4 10) (H 4 9) (lb 4) en

end UniformSixRelaxationProbe.Query22FixedDepthEightBoundary

#print axioms UniformSixRelaxationProbe.Query22FixedDepthEightBoundary.row4_forced
#print axioms UniformSixRelaxationProbe.Query22FixedDepthEightBoundary.row6_forced
#print axioms UniformSixRelaxationProbe.Query22FixedDepthEightBoundary.row5_forced
#print axioms UniformSixRelaxationProbe.Query22FixedDepthEightBoundary.no_extension
