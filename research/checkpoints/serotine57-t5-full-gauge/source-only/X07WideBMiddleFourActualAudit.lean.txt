import P196.X07WideBMiddleFourActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection Direct196Overflow

set_option pp.all true
set_option pp.fullNames true

#check (@X07WideBMiddleFourActual.actual_four_middle_word_cases :
  ∀ (t L m : Nat) (d e : Nat → Nat),
    110 ≤ t → 4 ≤ m →
    m+4 ≤ L → 2*m+10 ≤ L →
    Canonical (orbit 196 t) d L →
    carry (columnSum d L) L = 1 →
    (∀ s : Nat, s ≤ t → ¬ Palindrome (orbit 196 s)) →
    Palindrome (orbit 196 (t+1)) →
    wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11 →
    Canonical (orbit 196 (t-1)) e L →
    carry (columnSum e L) L = 0 →
    wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m →
    L = 2*(m+4)+4 →
    wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [0,0,0,0] ∨
      wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [5,15,15,5])

#print axioms X07WideBMiddleFourActual.actual_four_middle_word_cases
