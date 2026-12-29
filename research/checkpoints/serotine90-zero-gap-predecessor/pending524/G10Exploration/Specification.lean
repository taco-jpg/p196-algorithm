import P196.Foundations.LychrelDigitSums

/-!
Definition-only research checkpoint for the G10 adjacent-column search.
No enumeration count, completeness theorem, realizability theorem, or actual196
membership is asserted. This file has not been compiled. It is excluded from
the verified build. The final-row back entry is a synthetic storage field,
not a claim about the reflected carry of the actual terminal row.
-/

namespace P196.Direct196Nongrowth.Research.G10AdjacentWindow

structure WindowState where
  column : Nat → Nat
  low : Nat → Nat
  back : Nat → Nat

def growingAt (row : Nat) : Bool :=
  row == 0 || row == 2 || row == 6

def MatchedParents (u q s qb sb ql : Nat) : Prop :=
  (u = 9 ∧ q = 6 ∧ s = 12 ∧ qb = 0 ∧ sb = 1 ∧ ql = 0) ∨
  (u = 9 ∧ q = 15 ∧ s = 17 ∧ qb = 1 ∧ sb = 0 ∧ ql = 1) ∨
  (u = 10 ∧ q = 7 ∧ s = 13 ∧ qb = 0 ∧ sb = 0 ∧ ql = 0) ∨
  (u = 10 ∧ q = 16 ∧ s = 17 ∧ qb = 1 ∧ sb = 1 ∧ ql = 1) ∨
  (u = 11 ∧ q = 8 ∧ s = 13 ∧ qb = 0 ∧ sb = 1 ∧ ql = 0) ∨
  (u = 11 ∧ q = 17 ∧ s = 18 ∧ qb = 1 ∧ sb = 0 ∧ ql = 1)

def BoundedState (s : WindowState) : Prop :=
  ∀ row, row < 10 →
    s.column row ≤ 18 ∧ s.low row ≤ 1 ∧ s.back row ≤ 1

def AdjacentStep (old next : WindowState) : Prop :=
  BoundedState next ∧
  (∀ row, row < 10 →
    next.low row = (next.column row + old.low row) / 10) ∧
  next.back 9 = 0 ∧ next.column 9 ≤ 9 ∧
  (∀ row, row < 9 →
    old.back row = (next.column row + next.back row) / 10 ∧
    next.column (row + 1) =
      if growingAt row then
        (next.column row + old.low row) % 10 +
          (old.column row + old.back row) % 10
      else
        (next.column row + old.low row) % 10 +
          (next.column row + next.back row) % 10)

end P196.Direct196Nongrowth.Research.G10AdjacentWindow
