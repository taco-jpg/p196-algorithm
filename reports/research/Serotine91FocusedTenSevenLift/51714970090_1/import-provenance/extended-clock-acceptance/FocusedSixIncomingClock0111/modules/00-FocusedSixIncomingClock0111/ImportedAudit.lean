import P196.Direct196Nongrowth.FocusedSixIncomingClock0111

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (b c a e d : Nat → Nat) (X Y V W L : Nat)
    (hb : Canonical (orbit n (t-4)) b X)
    (hc : Canonical (orbit n (t-3)) c Y)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (options : List Word)
    (hp : (p,s,options) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]]),([1,7,15,11,4,5],[10,6,9,2,2,3],[[9,16,11,9,11,10]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[[9,16,11,9,11,11]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[[9,16,11,9,11,12]])] : List (Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    6 ≤ X ∧ 6 ≤ Y ∧ 6 ≤ V ∧ 6 ≤ W ∧
  columnSum b X 0 = 9 ∧ columnSum c Y 0 = 18 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] = s ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,columnSum a V 3,columnSum a V 4,columnSum a V 5] ∈ options ∧
  Y = X ∧ V = Y+1 ∧ W = V+1 ∧ L = W+1 ∧
  carry (columnSum b X) X = 0 ∧ carry (columnSum c Y) Y = 1 ∧
  carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
  carry (columnSum b X) (X-1) = 0 :=
  P196.Direct196Nongrowth.FocusedSixIncomingClock0111.numeric_after_six n t hn ht b c a e d X Y V W L hb hc ha he hd hL p s options hp hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (options : List Word)
    (hp : (p,s,options) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]]),([1,7,15,11,4,5],[10,6,9,2,2,3],[[9,16,11,9,11,10]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[[9,16,11,9,11,11]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[[9,16,11,9,11,12]])] : List (Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    ∃ (b c a e : Nat → Nat) (X Y V W : Nat),
      Canonical (orbit n (t-4)) b X ∧ Canonical (orbit n (t-3)) c Y ∧
      Canonical (orbit n (t-2)) a V ∧ Canonical (orbit n (t-1)) e W ∧
      6 ≤ X ∧ 6 ≤ Y ∧ 6 ≤ V ∧ 6 ≤ W ∧
  columnSum b X 0 = 9 ∧ columnSum c Y 0 = 18 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] = s ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,columnSum a V 3,columnSum a V 4,columnSum a V 5] ∈ options ∧
  Y = X ∧ V = Y+1 ∧ W = V+1 ∧ L = W+1 ∧
  carry (columnSum b X) X = 0 ∧ carry (columnSum c Y) Y = 1 ∧
  carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
  carry (columnSum b X) (X-1) = 0 :=
  P196.Direct196Nongrowth.FocusedSixIncomingClock0111.numeric_after_six_exists n t hn ht d L hd hL p s options hp hcurrent

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s : Word) (options : List Word)
    (hp : (p,s,options) ∈ ([([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]]),([1,7,15,11,4,5],[10,6,9,2,2,3],[[9,16,11,9,11,10]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[[9,16,11,9,11,11]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[[9,16,11,9,11,12]])] : List (Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    ∃ (b c a e : Nat → Nat) (X Y V W : Nat),
      Canonical (orbit 196 (t-4)) b X ∧ Canonical (orbit 196 (t-3)) c Y ∧
      Canonical (orbit 196 (t-2)) a V ∧ Canonical (orbit 196 (t-1)) e W ∧
      6 ≤ X ∧ 6 ≤ Y ∧ 6 ≤ V ∧ 6 ≤ W ∧
  columnSum b X 0 = 9 ∧ columnSum c Y 0 = 18 ∧
  [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] = s ∧
  [columnSum a V 0,columnSum a V 1,columnSum a V 2,columnSum a V 3,columnSum a V 4,columnSum a V 5] ∈ options ∧
  Y = X ∧ V = Y+1 ∧ W = V+1 ∧ L = W+1 ∧
  carry (columnSum b X) X = 0 ∧ carry (columnSum c Y) Y = 1 ∧
  carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 ∧
  carry (columnSum b X) (X-1) = 0 :=
  P196.Direct196Nongrowth.FocusedSixIncomingClock0111.actual196_history t d L hd hL p s options hp hcurrent

#print axioms P196.Direct196Nongrowth.FocusedSixIncomingClock0111.numeric_after_six
#print axioms P196.Direct196Nongrowth.FocusedSixIncomingClock0111.numeric_after_six_exists
#print axioms P196.Direct196Nongrowth.FocusedSixIncomingClock0111.actual196_history
