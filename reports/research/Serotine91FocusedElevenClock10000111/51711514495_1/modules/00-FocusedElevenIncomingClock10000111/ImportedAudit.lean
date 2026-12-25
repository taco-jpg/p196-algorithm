import P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ ([([1,7,15,11,4,5],[10,6,9,2,2,3],[9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])] : List (Word × Word × Word × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    13 ≤ L ∧ 20 ≤ t ∧ 2*L ≤ t+6 ∧ t+16 ≤ 4*L ∧
    ∃ (h a b c e f j k : Nat → Nat) (H A B C E F J K : Nat),
      Canonical (orbit 196 (t-8)) h H ∧
      Canonical (orbit 196 (t-7)) a A ∧
      Canonical (orbit 196 (t-6)) b B ∧
      Canonical (orbit 196 (t-5)) c C ∧
      Canonical (orbit 196 (t-4)) e E ∧
      Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧
      Canonical (orbit 196 (t-1)) k K ∧
      (6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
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
  carry (columnSum k K) K = 1 ∧ carry (columnSum e E) (E-1) = 0) ∧
      ∃ (q r u v : Word) (allowed : List Word),
        ([columnSum f F 0,columnSum f F 1,columnSum f F 2,columnSum f F 3,columnSum f F 4,columnSum f F 5],q,r,u,v,allowed) ∈ ([([18,16,13,5,15,4],[9,8,6,12,17,1],[4,14,2,16,8,0],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,13],[9,8,6,12,17,6],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]]),([18,16,13,5,15,5],[9,8,6,12,17,2],[4,14,2,16,8,1],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,14],[9,8,6,12,17,6],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]]),([18,16,13,5,15,6],[9,8,6,12,17,2],[4,14,2,16,8,1],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,15],[9,8,6,12,17,7],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]])] : List (Word × Word × Word × Word × Word × List Word)) ∧
        ((6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ E ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4] = [1,3,10,13,11] ∧
  [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4] = [2,7,1,8,4] ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4] = [4,14,2,16,8] ∧
  [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4] = [9,8,6,12,17] ∧
  A = F ∧ B = F ∧ C = F ∧ E = F ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e E) E = 0) ∧
  6 ≤ H ∧ [columnSum h H 0,columnSum h H 1,columnSum h H 2,columnSum h H 3,columnSum h H 4,columnSum h H 5] ∈ allowed ∧
  [columnSum a A 0,columnSum a A 1,columnSum a A 2,columnSum a A 3,columnSum a A 4,columnSum a A 5] = v ∧ [columnSum b B 0,columnSum b B 1,columnSum b B 2,columnSum b B 3,columnSum b B 4,columnSum b B 5] = u ∧
  [columnSum c C 0,columnSum c C 1,columnSum c C 2,columnSum c C 3,columnSum c C 4,columnSum c C 5] = r ∧ [columnSum e E 0,columnSum e E 1,columnSum e E 2,columnSum e E 3,columnSum e E 4,columnSum e E 5] = q ∧
  carry (columnSum h H) H = 1 ∧ A = H+1) ∧
        L = H+4 ∧
        [carry (columnSum h H) H,carry (columnSum a A) A,
         carry (columnSum b B) B,carry (columnSum c C) C,
         carry (columnSum e E) E,carry (columnSum f F) F,
         carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,0,0,1,1,1] :=
  P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111.actual196_history t d L hd hL p s z options hp hcurrent

#print axioms P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111.actual196_history
