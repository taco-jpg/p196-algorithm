import P196.Direct196Nongrowth.OldestSixLiftedFork

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : CheckedRows P196.Direct196Nongrowth.OldestSixLiftedFork.rankTree SevenColumn.prefixPredecessors :=
  P196.Direct196Nongrowth.OldestSixLiftedFork.checked_rows

example :
    ([([18,16,13,5,15,4],[9,8,6,12,17,1]),([9,8,6,12,17,1],[4,14,2,16,8,0]),([4,14,2,16,8,0],[2,7,1,8,4,0]),([2,7,1,8,4,0],[1,3,10,13,11,9]),([18,16,13,5,15,13],[9,8,6,12,17,6]),([9,8,6,12,17,6],[4,14,2,16,8,3]),([4,14,2,16,8,3],[2,7,1,8,4,1]),([2,7,1,8,4,1],[1,3,10,13,11,10]),([18,16,13,5,15,5],[9,8,6,12,17,2]),([9,8,6,12,17,2],[4,14,2,16,8,1]),([4,14,2,16,8,1],[2,7,1,8,4,0]),([18,16,13,5,15,14],[9,8,6,12,17,6]),([18,16,13,5,15,6],[9,8,6,12,17,2]),([18,16,13,5,15,15],[9,8,6,12,17,7]),([9,8,6,12,17,7],[4,14,2,16,8,3])] : List (Word × Word)).all (fun item => decide
      (SevenColumn.prefixPredecessors item.1 = [item.2] ∧
       item.1.length = 6 ∧ item.2.length = 6)) = true :=
  P196.Direct196Nongrowth.OldestSixLiftedFork.checked_lifted_rows

example :
    ([([1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]])] : List (Word × List Word)).all (fun item =>
      ((SevenColumn.prefixPredecessors item.1).all (fun w =>
        decide (w ∈ item.2) || checkBelow P196.Direct196Nongrowth.OldestSixLiftedFork.rankTree 7 w)) &&
      item.2.all (fun w => decide (w.length = 6 ∧ w[0]! = 10))) = true :=
  P196.Direct196Nongrowth.OldestSixLiftedFork.checked_fork_rows

example (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 6 ≤ L →
      lookup P196.Direct196Nongrowth.OldestSixLiftedFork.rankTree ([columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5]) = some r →
      t ≤ r :=
  P196.Direct196Nongrowth.OldestSixLiftedFork.numeric_time_le_rank n hn t

example
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (f a b c e d : Nat → Nat) (V A B C E L : Nat)
    (hf : Canonical (orbit n (t-5)) f V)
    (ha : Canonical (orbit n (t-4)) a A)
    (hb : Canonical (orbit n (t-3)) b B)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e E)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p q r s z : Word) (allowed : List Word)
    (hp : (p,q,r,s,z,allowed) ∈ ([([18,16,13,5,15,4],[9,8,6,12,17,1],[4,14,2,16,8,0],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,13],[9,8,6,12,17,6],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]]),([18,16,13,5,15,5],[9,8,6,12,17,2],[4,14,2,16,8,1],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,14],[9,8,6,12,17,6],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]]),([18,16,13,5,15,6],[9,8,6,12,17,2],[4,14,2,16,8,1],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,15],[9,8,6,12,17,7],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]])] : List (Word × Word × Word × Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    ((6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ E ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = [1,3,10,13,11] ∧
  [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = [2,7,1,8,4] ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = [4,14,2,16,8] ∧
  [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4] = [9,8,6,12,17] ∧
  A = L ∧ B = L ∧ C = L ∧ E = L ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e E) E = 0) ∧
  6 ≤ V ∧ [columnSum f V 0,columnSum f V 1,columnSum f V 2,columnSum f V 3,columnSum f V 4,columnSum f V 5] ∈ allowed ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4,columnSum a A 5] = z ∧ [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4,columnSum b B 5] = s ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4,columnSum c C 5] = r ∧ [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4,columnSum e E 5] = q ∧
  carry (columnSum f V) V = 1 ∧ A = V+1) :=
  P196.Direct196Nongrowth.OldestSixLiftedFork.numeric_after_twelve_history n t hn ht f a b c e d V A B C E L hf ha hb hc he hd hL p q r s z allowed hp hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L)
    (p q r s z : Word) (allowed : List Word)
    (hp : (p,q,r,s,z,allowed) ∈ ([([18,16,13,5,15,4],[9,8,6,12,17,1],[4,14,2,16,8,0],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,13],[9,8,6,12,17,6],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]]),([18,16,13,5,15,5],[9,8,6,12,17,2],[4,14,2,16,8,1],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,14],[9,8,6,12,17,6],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]]),([18,16,13,5,15,6],[9,8,6,12,17,2],[4,14,2,16,8,1],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,15],[9,8,6,12,17,7],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]])] : List (Word × Word × Word × Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    ∃ (f a b c e : Nat → Nat) (V A B C E : Nat),
      Canonical (orbit n (t-5)) f V ∧ Canonical (orbit n (t-4)) a A ∧
      Canonical (orbit n (t-3)) b B ∧ Canonical (orbit n (t-2)) c C ∧
      Canonical (orbit n (t-1)) e E ∧
      ((6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ E ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = [1,3,10,13,11] ∧
  [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = [2,7,1,8,4] ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = [4,14,2,16,8] ∧
  [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4] = [9,8,6,12,17] ∧
  A = L ∧ B = L ∧ C = L ∧ E = L ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e E) E = 0) ∧
  6 ≤ V ∧ [columnSum f V 0,columnSum f V 1,columnSum f V 2,columnSum f V 3,columnSum f V 4,columnSum f V 5] ∈ allowed ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4,columnSum a A 5] = z ∧ [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4,columnSum b B 5] = s ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4,columnSum c C 5] = r ∧ [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4,columnSum e E 5] = q ∧
  carry (columnSum f V) V = 1 ∧ A = V+1) :=
  P196.Direct196Nongrowth.OldestSixLiftedFork.numeric_after_twelve_history_exists n t hn ht d L hd hL p q r s z allowed hp hcurrent

#print axioms P196.Direct196Nongrowth.OldestSixLiftedFork.checked_rows
#print axioms P196.Direct196Nongrowth.OldestSixLiftedFork.checked_lifted_rows
#print axioms P196.Direct196Nongrowth.OldestSixLiftedFork.checked_fork_rows
#print axioms P196.Direct196Nongrowth.OldestSixLiftedFork.numeric_time_le_rank
#print axioms P196.Direct196Nongrowth.OldestSixLiftedFork.numeric_after_twelve_history
#print axioms P196.Direct196Nongrowth.OldestSixLiftedFork.numeric_after_twelve_history_exists
