import P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor

namespace P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor.ImportedFullAudit
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 3 ≤ N)
    (h0 : nextColumns q N 0 = 7) (h1 : nextColumns q N 1 = 1)
    (h2 : nextColumns q N 2 = 4) :
    carry q N = 0 ∧ q 0 = 3 ∧ q 1 = 10 ∧ q 2 = 11 ∧
    carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    backCarry q N 1 = 1 ∧ backCarry q N 2 = 1 ∧ backCarry q N 3 = 1 := by
  exact P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor.child_seven_one_four_predecessor
    q N hq hN h0 h1 h2

example (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (h0 : nextColumns q N 0 = 7) (h1 : nextColumns q N 1 = 1)
    (h2 : nextColumns q N 2 = 4) (h3 : nextColumns q N 3 = 9)
    (h4 : nextColumns q N 4 = 17 ∨ nextColumns q N 4 = 9 ∨
      nextColumns q N 4 = 14) :
    carry q N = 0 ∧ q 0 = 3 ∧ q 1 = 10 ∧ q 2 = 11 ∧ q 3 = 14 ∧
    carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
    backCarry q N 1 = 1 ∧ backCarry q N 2 = 1 ∧
    backCarry q N 3 = 1 ∧ backCarry q N 4 = 0 ∧
    ((nextColumns q N 4 = 17 ∧ q 4 = 8 ∧
        carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
      (nextColumns q N 4 = 9 ∧ q 4 = 4 ∧
        carry q 5 = 0 ∧ backCarry q N 5 = 0) ∨
      (nextColumns q N 4 = 9 ∧ q 4 = 9 ∧
        carry q 5 = 1 ∧ backCarry q N 5 = 0) ∨
      (nextColumns q N 4 = 14 ∧ q 4 = 6 ∧
        carry q 5 = 0 ∧ backCarry q N 5 = 1)) := by
  exact P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor.child_seven_one_four_nine_predecessor
    q N hq hN h0 h1 h2 h3 h4

example (n t : Nat) (ht : 1 ≤ t) (e d : Nat → Nat) (N M : Nat)
    (he : Canonical (orbit n (t - 1)) e N)
    (hd : Canonical (orbit n t) d M) (hN : 5 ≤ N)
    (hPrefix : columnSum d M 0 = 7 ∧ columnSum d M 1 = 1 ∧
      columnSum d M 2 = 4 ∧ columnSum d M 3 = 9 ∧
      (columnSum d M 4 = 17 ∨ columnSum d M 4 = 9 ∨
        columnSum d M 4 = 14)) :
    carry (columnSum e N) N = 0 ∧ M = N ∧
    (∀ i, i < M → nextColumns (columnSum e N) N i = columnSum d M i) ∧
    (columnSum e N) 0 = 3 ∧ (columnSum e N) 1 = 10 ∧ (columnSum e N) 2 = 11 ∧ (columnSum e N) 3 = 14 ∧
    carry (columnSum e N) 1 = 0 ∧ carry (columnSum e N) 2 = 1 ∧ carry (columnSum e N) 3 = 1 ∧ carry (columnSum e N) 4 = 1 ∧
    backCarry (columnSum e N) N 1 = 1 ∧ backCarry (columnSum e N) N 2 = 1 ∧
    backCarry (columnSum e N) N 3 = 1 ∧ backCarry (columnSum e N) N 4 = 0 ∧
    ((columnSum d M 4 = 17 ∧ (columnSum e N) 4 = 8 ∧
        carry (columnSum e N) 5 = 0 ∧ backCarry (columnSum e N) N 5 = 0) ∨
      (columnSum d M 4 = 9 ∧ (columnSum e N) 4 = 4 ∧
        carry (columnSum e N) 5 = 0 ∧ backCarry (columnSum e N) N 5 = 0) ∨
      (columnSum d M 4 = 9 ∧ (columnSum e N) 4 = 9 ∧
        carry (columnSum e N) 5 = 1 ∧ backCarry (columnSum e N) N 5 = 0) ∨
      (columnSum d M 4 = 14 ∧ (columnSum e N) 4 = 6 ∧
        carry (columnSum e N) 5 = 0 ∧ backCarry (columnSum e N) N 5 = 1)) := by
  exact P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor.child_seven_one_four_nine_actual_predecessor
    n t ht e d N M he hd hN hPrefix

#print axioms P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor.child_seven_one_four_predecessor
#print axioms P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor.child_seven_one_four_nine_predecessor
#print axioms P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor.child_seven_one_four_nine_actual_predecessor
end P196.Direct196Nongrowth.ChildSevenOneFourNinePredecessor.ImportedFullAudit
