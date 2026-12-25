import P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (a b c e f j k d : Nat → Nat) (A B C E F J K L : Nat)
    (ha : Canonical (orbit n (t-7)) a A)
    (hb : Canonical (orbit n (t-6)) b B)
    (hc : Canonical (orbit n (t-5)) c C)
    (he : Canonical (orbit n (t-4)) e E)
    (hf : Canonical (orbit n (t-3)) f F)
    (hj : Canonical (orbit n (t-2)) j J)
    (hk : Canonical (orbit n (t-1)) k K)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ ([([1,7,15,11,4,5],[10,6,9,2,2,3],[9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])] : List (Word × Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = [1,3,10,13,11] ∧
  [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = [2,7,1,8,4] ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = [4,14,2,16,8] ∧
  [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4] = [9,8,6,12,17] ∧
  [columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4,columnSum f F 5] ∈ options ∧
  [columnSum j J 0,columnSum j J 1,columnSum j J 2,columnSum j J 3,columnSum j J 4,columnSum j J 5] = z ∧ [columnSum k K 0,columnSum k K 1,columnSum k K 2,columnSum k K 3,columnSum k K 4,columnSum k K 5] = s ∧
  A = F ∧ B = F ∧ C = F ∧ E = F ∧ J = F+1 ∧ K = F+2 ∧ L = F+3 ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e E) E = 0 ∧
  carry (columnSum f F) F = 1 ∧ carry (columnSum j J) J = 1 ∧
  carry (columnSum k K) K = 1 ∧ carry (columnSum e E) (E-1) = 0 :=
  P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111.numeric_after_eight n t hn ht a b c e f j k d A B C E F J K L ha hb hc he hf hj hk hd hL p s z options hp hcurrent

example
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ ([([1,7,15,11,4,5],[10,6,9,2,2,3],[9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])] : List (Word × Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    ∃ (a b c e f j k : Nat → Nat) (A B C E F J K : Nat),
      Canonical (orbit n (t-7)) a A ∧
      Canonical (orbit n (t-6)) b B ∧
      Canonical (orbit n (t-5)) c C ∧
      Canonical (orbit n (t-4)) e E ∧
      Canonical (orbit n (t-3)) f F ∧
      Canonical (orbit n (t-2)) j J ∧
      Canonical (orbit n (t-1)) k K ∧
      6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = [1,3,10,13,11] ∧
  [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = [2,7,1,8,4] ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = [4,14,2,16,8] ∧
  [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4] = [9,8,6,12,17] ∧
  [columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4,columnSum f F 5] ∈ options ∧
  [columnSum j J 0,columnSum j J 1,columnSum j J 2,columnSum j J 3,columnSum j J 4,columnSum j J 5] = z ∧ [columnSum k K 0,columnSum k K 1,columnSum k K 2,columnSum k K 3,columnSum k K 4,columnSum k K 5] = s ∧
  A = F ∧ B = F ∧ C = F ∧ E = F ∧ J = F+1 ∧ K = F+2 ∧ L = F+3 ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e E) E = 0 ∧
  carry (columnSum f F) F = 1 ∧ carry (columnSum j J) J = 1 ∧
  carry (columnSum k K) K = 1 ∧ carry (columnSum e E) (E-1) = 0 :=
  P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111.numeric_after_eight_exists n t hn ht d L hd hL p s z options hp hcurrent

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ ([([1,7,15,11,4,5],[10,6,9,2,2,3],[9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])] : List (Word × Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    13 ≤ L ∧ 20 ≤ t ∧ 2*L ≤ t+6 ∧ t+16 ≤ 4*L ∧
    ∃ (a b c e f j k : Nat → Nat) (A B C E F J K : Nat),
      Canonical (orbit 196 (t-7)) a A ∧
      Canonical (orbit 196 (t-6)) b B ∧
      Canonical (orbit 196 (t-5)) c C ∧
      Canonical (orbit 196 (t-4)) e E ∧
      Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧
      Canonical (orbit 196 (t-1)) k K ∧
      6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = [1,3,10,13,11] ∧
  [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = [2,7,1,8,4] ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = [4,14,2,16,8] ∧
  [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4] = [9,8,6,12,17] ∧
  [columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4,columnSum f F 5] ∈ options ∧
  [columnSum j J 0,columnSum j J 1,columnSum j J 2,columnSum j J 3,columnSum j J 4,columnSum j J 5] = z ∧ [columnSum k K 0,columnSum k K 1,columnSum k K 2,columnSum k K 3,columnSum k K 4,columnSum k K 5] = s ∧
  A = F ∧ B = F ∧ C = F ∧ E = F ∧ J = F+1 ∧ K = F+2 ∧ L = F+3 ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e E) E = 0 ∧
  carry (columnSum f F) F = 1 ∧ carry (columnSum j J) J = 1 ∧
  carry (columnSum k K) K = 1 ∧ carry (columnSum e E) (E-1) = 0 :=
  P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111.actual196_history t d L hd hL p s z options hp hcurrent

#print axioms P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111.numeric_after_eight
#print axioms P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111.numeric_after_eight_exists
#print axioms P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111.actual196_history
