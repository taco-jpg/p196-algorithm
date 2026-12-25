import P196.Direct196Nongrowth.FocusedTenOlderRows

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    ([([18,7,4,5,2],[9,3,12,2,1]),([9,3,12,2,1],[4,11,15,10,10]),([18,7,4,5,11],[9,3,12,2,5]),([9,3,12,2,5],[4,11,15,10,12]),([18,16,13,5,2],[9,8,6,12,10]),([9,8,6,12,10],[4,14,2,16,4]),([4,14,2,16,4],[2,7,1,8,2]),([2,7,1,8,2],[1,3,10,13,10]),([18,16,13,5,11],[9,8,6,12,15]),([9,8,6,12,15],[4,14,2,16,7]),([4,14,2,16,7],[2,7,1,8,3]),([2,7,1,8,3],[1,3,10,13,11])] : List (Word × Word)).all (fun item => decide
      (SevenColumn.prefixPredecessors item.1 = [item.2] ∧
       item.1.length = 5 ∧ item.2.length = 5 ∧
       (item.2[0]! ≠ item.2[4]! ∨ item.2[1]! ≠ item.2[3]!) ∧
       (10 < item.1[0]! ∨ item.2[0]! ≤ 8))) = true  :=
  P196.Direct196Nongrowth.FocusedTenOlderRows.checked_forced_rows

example
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (hp : (p,s) ∈ ([([18,7,4,5,2],[9,3,12,2,1]),([9,3,12,2,1],[4,11,15,10,10]),([18,7,4,5,11],[9,3,12,2,5]),([9,3,12,2,5],[4,11,15,10,12]),([18,16,13,5,2],[9,8,6,12,10]),([9,8,6,12,10],[4,14,2,16,4]),([4,14,2,16,4],[2,7,1,8,2]),([2,7,1,8,2],[1,3,10,13,10]),([18,16,13,5,11],[9,8,6,12,15]),([9,8,6,12,15],[4,14,2,16,7]),([4,14,2,16,7],[2,7,1,8,3]),([2,7,1,8,3],[1,3,10,13,11])] : List (Word × Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] = p) :
    6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4] = s ∧
      carry (columnSum e W) W = 0 ∧ L = W :=
  P196.Direct196Nongrowth.FocusedTenOlderRows.numeric_forced_nongrowth n t ht e d W L he hd hL p s hp hcurrent

example
    (n t : Nat) (ht : 2 ≤ t)
    (c e d : Nat → Nat) (C W L : Nat)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p q r : Word) (hp : (p,q,r) ∈ ([([18,7,4,5,2],[9,3,12,2,1],[4,11,15,10,10]),([18,7,4,5,11],[9,3,12,2,5],[4,11,15,10,12])] : List (Word × Word × Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] = p) :
    (
    6 ≤ C ∧ 6 ≤ W ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = r ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4] = q ∧
  C = L ∧ W = L ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e W) W = 0
  ) :=
  P196.Direct196Nongrowth.FocusedTenOlderRows.numeric_two_nongrowth n t ht c e d C W L hc he hd hL p q r hp hcurrent

example
    (n t : Nat) (ht : 4 ≤ t)
    (a b c e d : Nat → Nat) (A B C W L : Nat)
    (ha : Canonical (orbit n (t-4)) a A)
    (hb : Canonical (orbit n (t-3)) b B)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p q r s z : Word) (hp : (p,q,r,s,z) ∈ ([([18,16,13,5,2],[9,8,6,12,10],[4,14,2,16,4],[2,7,1,8,2],[1,3,10,13,10]),([18,16,13,5,11],[9,8,6,12,15],[4,14,2,16,7],[2,7,1,8,3],[1,3,10,13,11])] : List (Word × Word × Word × Word × Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] = p) :
    (
    6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ W ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = z ∧ [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = s ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = r ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4] = q ∧
  A = L ∧ B = L ∧ C = L ∧ W = L ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e W) W = 0
  ) :=
  P196.Direct196Nongrowth.FocusedTenOlderRows.numeric_four_nongrowth n t ht a b c e d A B C W L ha hb hc he hd hL p q r s z hp hcurrent

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s : Word) (zs : List Word) (hp : (p,s,zs) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]])] : List (Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    14 ≤ L ∧ 21 ≤ t ∧ 2*L ≤ t+7 ∧ t+20 ≤ 4*L ∧
    ∃ (e f j k : Nat → Nat) (E F J K : Nat),
      Canonical (orbit 196 (t-4)) e E ∧ Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧ Canonical (orbit 196 (t-1)) k K ∧
      ∃ (z : Word) (options : List Word),
        (p,s,z,options) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,2],[[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,3],[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,12],[[18,16,13,5,2,9]])] : List (Word × Word × Word × List Word)) ∧ (
    6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
  columnSum e E 0 = 9 ∧ columnSum f F 0 = 18 ∧
  [columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4,columnSum f F 5] ∈ options ∧
  [columnSum j J 0,columnSum j J 1,columnSum j J 2,columnSum j J 3,columnSum j J 4,columnSum j J 5] = z ∧ [columnSum k K 0,columnSum k K 1,columnSum k K 2,columnSum k K 3,columnSum k K 4,columnSum k K 5] = s ∧
  E = F ∧ J = F+1 ∧ K = F+2 ∧ L = F+3 ∧
  carry (columnSum e E) E = 0 ∧ carry (columnSum f F) F = 1 ∧
  carry (columnSum j J) J = 1 ∧ carry (columnSum k K) K = 1 ∧
  carry (columnSum e E) (E-1) = 0
  ) ∧
        (
    (∃ (q r : Word) (c : Nat → Nat) (C : Nat),
    ([columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4],q,r) ∈ ([([18,7,4,5,2],[9,3,12,2,1],[4,11,15,10,10]),([18,7,4,5,11],[9,3,12,2,5],[4,11,15,10,12])] : List (Word × Word × Word)) ∧
    Canonical (orbit 196 (t-5)) c C ∧ (
    6 ≤ C ∧ 6 ≤ E ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = r ∧ [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4] = q ∧
  C = F ∧ E = F ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e E) E = 0
  )) ∨
  (∃ (q r u v : Word) (a b c : Nat → Nat) (A B C : Nat),
    ([columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4],q,r,u,v) ∈ ([([18,16,13,5,2],[9,8,6,12,10],[4,14,2,16,4],[2,7,1,8,2],[1,3,10,13,10]),([18,16,13,5,11],[9,8,6,12,15],[4,14,2,16,7],[2,7,1,8,3],[1,3,10,13,11])] : List (Word × Word × Word × Word × Word)) ∧
    Canonical (orbit 196 (t-7)) a A ∧ Canonical (orbit 196 (t-6)) b B ∧
    Canonical (orbit 196 (t-5)) c C ∧ (
    6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ E ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = v ∧ [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = u ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = r ∧ [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4] = q ∧
  A = F ∧ B = F ∧ C = F ∧ E = F ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e E) E = 0
  ))
  ) :=
  P196.Direct196Nongrowth.FocusedTenOlderRows.actual196_older_history t d L hd hL p s zs hp hcurrent

#print axioms P196.Direct196Nongrowth.FocusedTenOlderRows.checked_forced_rows
#print axioms P196.Direct196Nongrowth.FocusedTenOlderRows.numeric_forced_nongrowth
#print axioms P196.Direct196Nongrowth.FocusedTenOlderRows.numeric_two_nongrowth
#print axioms P196.Direct196Nongrowth.FocusedTenOlderRows.numeric_four_nongrowth
#print axioms P196.Direct196Nongrowth.FocusedTenOlderRows.actual196_older_history
