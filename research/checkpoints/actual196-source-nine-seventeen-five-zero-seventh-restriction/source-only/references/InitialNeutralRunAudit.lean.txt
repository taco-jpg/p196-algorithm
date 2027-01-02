import P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard

open DecimalDigits FoldedDecimal
open Direct196Nongrowth (DoubleLowGuard)

set_option autoImplicit false
set_option Elab.async false

example
    (L : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : 4≤L)
    (flat : carry B L=0) (zero : B 2=0) (four : B 3=4)
    (guarded : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3))) :
    carry B 4=0 ∧ carry B (L-4)=1 ∧
      carry (nextColumns B L) (L-4)=1 :=
  P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.zero_four_guard_boundary L B ad room flat zero four guarded

#check P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.zero_four_guard_boundary
#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.zero_four_guard_boundary

example
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : n<L)
    (flat : carry B L=0) (nine : B n=9)
    (low : carry B n=0) (high : carry B (L-n)=1)
    (nextHigh : carry (nextColumns B L) (L-n)=1) :
    carry B (n+1)=0 ∧ carry B (L-(n+1))=1 ∧
      nextColumns B L n=9 ∧
      carry (nextColumns B L) (L-(n+1))=1 :=
  P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_neutral_boundary_step L n B ad room flat nine low high nextHigh

#check P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_neutral_boundary_step
#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_neutral_boundary_step

example
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : n<L)
    (flat : carry B L=0)
    (low : carry B n=0) (high : carry B (L-n)=1)
    (nextHigh : carry (nextColumns B L) (L-n)=1) :
    B n=9 ∨ 14≤B n :=
  P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_reflected_boundary_gap L n B ad room flat low high nextHigh

#check P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_reflected_boundary_gap
#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_reflected_boundary_gap

example
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : 4+n<L)
    (flat : carry B L=0) (zero : B 2=0) (four : B 3=4)
    (guarded : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3)))
    (neutral : ∀ j,4≤j → j<4+n → B j=9) :
    carry B (4+n)=0 ∧ carry B (L-(4+n))=1 ∧
      carry (nextColumns B L) (L-(4+n))=1 ∧
      (B (4+n)=9 ∨ 14≤B (4+n)) :=
  P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_zero_four_neutral_run_guard L n B ad room flat zero four guarded neutral

#check P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_zero_four_neutral_run_guard
#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_zero_four_neutral_run_guard
