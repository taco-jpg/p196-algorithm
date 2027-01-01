import P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthBoundedHistory

namespace P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthBoundedHistory.Audit
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthHistory
open P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound
open P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthBoundedHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000

example
    (t W u : Nat) (d : Nat → Nat) (history : ThreeSixthEarlierHistory t W u d) :
    BoundedThreeSixthEarlierHistory t W u d := by
  exact refine_supplied_bounded_three_sixth_history t W u d history

example
    (t W u : Nat) (d : Nat → Nat) (room : 6≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4,columnSum d W 5]=[9,14,10,3,10-u,9+u]) :
    BoundedThreeSixthEarlierHistory t W u d := by
  exact actual_nine_fourteen_ten_three_sixth_bounded_history t W u d room hu can word

example
    (t W u : Nat) (d : Nat → Nat) (history : BoundedThreeSixthEarlierHistory t W u d) :
    ThreeSixthEarlierHistory t W u d := by
  exact bounded_three_sixth_history_forget t W u d history

example (k W : Nat) (d : Nat → Nat) :
    OriginalThreeHistory k W d ↔
    (14 ≤ k ∧ 10 ≤ W ∧
      ∃ p q r : Nat → Nat, ∃ N : Nat,
        Canonical (orbit 196 (k-1)) p W ∧
        Canonical (orbit 196 (k-2)) q W ∧
        Canonical (orbit 196 (k-3)) r N ∧
        Admissible W (columnSum p W) ∧
        Admissible W (columnSum q W) ∧
        Admissible N (columnSum r N) ∧ 9 ≤ N ∧
        carry (columnSum p W) W = 0 ∧
        carry (columnSum q W) W = 0 ∧
        nextWidth (columnSum p W) W = W ∧
        nextWidth (columnSum q W) W = W ∧
        nextWidth (columnSum r N) N = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p W) W i = columnSum d W i) ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum q W) W i = columnSum p W i) ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum r N) N i = columnSum q W i) ∧
        [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
          [4,17,4,11] ∧
        [carry (columnSum p W) 0,carry (columnSum p W) 1,
          carry (columnSum p W) 2,carry (columnSum p W) 3,carry (columnSum p W) 4] =
          [0,0,1,0,1] ∧
        [carry (columnSum p W) W,carry (columnSum p W) (W-1),
          carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),carry (columnSum p W) (W-4)] =
          [0,1,0,1,1] ∧
        [columnSum q W 0,columnSum q W 1,columnSum q W 2,columnSum q W 3] =
          [2,8,12,5] ∧
        [carry (columnSum q W) 0,carry (columnSum q W) 1,
          carry (columnSum q W) 2,carry (columnSum q W) 3,carry (columnSum q W) 4] =
          [0,0,0,1,0] ∧
        [carry (columnSum q W) W,carry (columnSum q W) (W-1),
          carry (columnSum q W) (W-2),carry (columnSum q W) (W-3),carry (columnSum q W) (W-4)] =
          [0,0,1,0,0] ∧
        ((carry (columnSum r N) N = 0 ∧ N = W ∧ 16 ≤ k ∧
          [columnSum r N 0,columnSum r N 1,columnSum r N 2,columnSum r N 3] =
            [1,4,6,2] ∧
          [carry (columnSum r N) 0,carry (columnSum r N) 1,
            carry (columnSum r N) 2,carry (columnSum r N) 3,carry (columnSum r N) 4] =
            [0,0,0,0,0] ∧
          [carry (columnSum r N) N,carry (columnSum r N) (N-1),
            carry (columnSum r N) (N-2),carry (columnSum r N) (N-3),carry (columnSum r N) (N-4)] =
            [0,0,0,0,1] ∧
          ∃ s : Nat → Nat, ∃ M : Nat,
            Canonical (orbit 196 (k-4)) s M ∧ Admissible M (columnSum s M) ∧
            9 ≤ M ∧ M+1 = N ∧ carry (columnSum s M) M = 1 ∧
            nextWidth (columnSum s M) M = N ∧
            (∀ i : Nat, i < N →
              nextColumns (columnSum s M) M i = columnSum r N i) ∧
            ∃ b : Nat, b ≤ 1 ∧
              [columnSum s M 0,columnSum s M 1,columnSum s M 2,columnSum s M 3] =
                [10,3+9*b,12,9] ∧
              [carry (columnSum s M) 0,carry (columnSum s M) 1,
                carry (columnSum s M) 2,carry (columnSum s M) 3,carry (columnSum s M) 4] =
                [0,1,b,1,1] ∧
              [carry (columnSum s M) M,carry (columnSum s M) (M-1),
                carry (columnSum s M) (M-2),carry (columnSum s M) (M-3),carry (columnSum s M) (M-4)] =
                [1,b,1,0,0]) ∨
         (carry (columnSum r N) N = 1 ∧ N+1 = W ∧
          ∃ z : Nat, z ≤ 1 ∧ z = carry (columnSum r N) (N-1) ∧
            [columnSum r N 0,columnSum r N 1,columnSum r N 2,columnSum r N 3] =
              [11,6+9*z,15,9] ∧
            [carry (columnSum r N) 0,carry (columnSum r N) 1,
              carry (columnSum r N) 2,carry (columnSum r N) 3,carry (columnSum r N) 4] =
              [0,1,z,1,1] ∧
            [carry (columnSum r N) N,carry (columnSum r N) (N-1),
              carry (columnSum r N) (N-2),carry (columnSum r N) (N-3),carry (columnSum r N) (N-4)] =
              [1,z,1,0,0]))) := by
  rfl

example (t W u : Nat) (d : Nat → Nat) :
    ThreeSixthEarlierHistory t W u d ↔
    (OriginalThreeHistory t W d ∧
    Canonical (orbit 196 t) d W ∧ 6≤W ∧ u<2 ∧
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4,columnSum d W 5]=[9,14,10,3,10-u,9+u] ∧
    16≤t ∧ 10≤W ∧
    ∃ p q r s : Nat → Nat, ∃ M b v n : Nat,
      Canonical (orbit 196 (t-1)) p W ∧
      Canonical (orbit 196 (t-2)) q W ∧
      Canonical (orbit 196 (t-3)) r W ∧
      Canonical (orbit 196 (t-4)) s M ∧
      Admissible W (columnSum p W) ∧ Admissible W (columnSum q W) ∧
      Admissible W (columnSum r W) ∧ Admissible M (columnSum s M) ∧
      9≤M ∧ M+1=W ∧ b≤1 ∧ v≤1 ∧ v≤u ∧ n≤1 ∧ (u=0 → n=1) ∧
      carry (columnSum p W) W=0 ∧ carry (columnSum q W) W=0 ∧
      carry (columnSum r W) W=0 ∧ carry (columnSum s M) M=1 ∧
      nextWidth (columnSum p W) W=W ∧ nextWidth (columnSum q W) W=W ∧
      nextWidth (columnSum r W) W=W ∧ nextWidth (columnSum s M) M=W ∧
      (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum d W i) ∧
      (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
      (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
      (∀ i, i<W → nextColumns (columnSum s M) M i=columnSum r W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,
        columnSum p W 3,columnSum p W 4,columnSum p W 5]=[4,17,4,11,14,14-10*u] ∧
      [columnSum q W 0,columnSum q W 1,columnSum q W 2,
        columnSum q W 3,columnSum q W 4,columnSum q W 5]=[2,8,12,5,7,7-5*u] ∧
      [columnSum r W 0,columnSum r W 1,columnSum r W 2,
        columnSum r W 3,columnSum r W 4,columnSum r W 5]=[1,4,6,2,13,13-3*u] ∧
      [columnSum s M 0,columnSum s M 1,columnSum s M 2,
        columnSum s M 3,columnSum s M 4,columnSum s M 5]=[10,3+9*b,12,9,3,9-2*u+9*v] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
        carry (columnSum p W) 3,carry (columnSum p W) 4,carry (columnSum p W) 5,
        carry (columnSum p W) 6]=[0,0,1,0,1,1,1-u] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),carry (columnSum p W) (W-2),
        carry (columnSum p W) (W-3),carry (columnSum p W) (W-4),
        carry (columnSum p W) (W-5),carry (columnSum p W) (W-6)]=[0,1,0,1,1,1-u,u] ∧
      [carry (columnSum q W) 0,carry (columnSum q W) 1,carry (columnSum q W) 2,
        carry (columnSum q W) 3,carry (columnSum q W) 4,carry (columnSum q W) 5,
        carry (columnSum q W) 6]=[0,0,0,1,0,0,0] ∧
      [carry (columnSum q W) W,carry (columnSum q W) (W-1),carry (columnSum q W) (W-2),
        carry (columnSum q W) (W-3),carry (columnSum q W) (W-4),
        carry (columnSum q W) (W-5),carry (columnSum q W) (W-6)]=[0,0,1,0,0,0,0] ∧
      [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,
        carry (columnSum r W) 3,carry (columnSum r W) 4,carry (columnSum r W) 5,
        carry (columnSum r W) 6]=[0,0,0,0,0,1,1] ∧
      [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),
        carry (columnSum r W) (W-3),carry (columnSum r W) (W-4),
        carry (columnSum r W) (W-5),carry (columnSum r W) (W-6)]=[0,0,0,0,1,1,u] ∧
      [carry (columnSum s M) 0,carry (columnSum s M) 1,carry (columnSum s M) 2,
        carry (columnSum s M) 3,carry (columnSum s M) 4,carry (columnSum s M) 5,
        carry (columnSum s M) 6]=[0,1,b,1,1,0,v] ∧
      [carry (columnSum s M) M,carry (columnSum s M) (M-1),carry (columnSum s M) (M-2),
        carry (columnSum s M) (M-3),carry (columnSum s M) (M-4),
        carry (columnSum s M) (M-5),carry (columnSum s M) (M-6)]=[1,b,1,0,0,1-u+v,n]) := by
  rfl

example (t W u : Nat) (d : Nat → Nat) :
    BoundedThreeSixthEarlierHistory t W u d ↔
    (ThreeSixthEarlierHistory t W u d ∧
  OriginalThreeHistory t W d ∧
    Canonical (orbit 196 t) d W ∧ 6≤W ∧ u<2 ∧
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4,columnSum d W 5]=[9,14,10,3,10-u,9+u] ∧
    16≤t ∧ 10≤W ∧
    ∃ p q r s : Nat → Nat, ∃ M b v n : Nat,
      Canonical (orbit 196 (t-1)) p W ∧
      Canonical (orbit 196 (t-2)) q W ∧
      Canonical (orbit 196 (t-3)) r W ∧
      Canonical (orbit 196 (t-4)) s M ∧
      Admissible W (columnSum p W) ∧ Admissible W (columnSum q W) ∧
      Admissible W (columnSum r W) ∧ Admissible M (columnSum s M) ∧
      9≤M ∧ M+1=W ∧ b≤1 ∧ v≤1 ∧ v≤u ∧ n≤1 ∧ (u=0 → n=1) ∧
      carry (columnSum p W) W=0 ∧ carry (columnSum q W) W=0 ∧
      carry (columnSum r W) W=0 ∧ carry (columnSum s M) M=1 ∧
      nextWidth (columnSum p W) W=W ∧ nextWidth (columnSum q W) W=W ∧
      nextWidth (columnSum r W) W=W ∧ nextWidth (columnSum s M) M=W ∧
      (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum d W i) ∧
      (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
      (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
      (∀ i, i<W → nextColumns (columnSum s M) M i=columnSum r W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,
        columnSum p W 3,columnSum p W 4,columnSum p W 5]=[4,17,4,11,14,14-10*u] ∧
      [columnSum q W 0,columnSum q W 1,columnSum q W 2,
        columnSum q W 3,columnSum q W 4,columnSum q W 5]=[2,8,12,5,7,7-5*u] ∧
      [columnSum r W 0,columnSum r W 1,columnSum r W 2,
        columnSum r W 3,columnSum r W 4,columnSum r W 5]=[1,4,6,2,13,13-3*u] ∧
      [columnSum s M 0,columnSum s M 1,columnSum s M 2,
        columnSum s M 3,columnSum s M 4,columnSum s M 5]=[10,3+9*b,12,9,3,9-2*u+9*v] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
        carry (columnSum p W) 3,carry (columnSum p W) 4,carry (columnSum p W) 5,
        carry (columnSum p W) 6]=[0,0,1,0,1,1,1-u] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),carry (columnSum p W) (W-2),
        carry (columnSum p W) (W-3),carry (columnSum p W) (W-4),
        carry (columnSum p W) (W-5),carry (columnSum p W) (W-6)]=[0,1,0,1,1,1-u,u] ∧
      [carry (columnSum q W) 0,carry (columnSum q W) 1,carry (columnSum q W) 2,
        carry (columnSum q W) 3,carry (columnSum q W) 4,carry (columnSum q W) 5,
        carry (columnSum q W) 6]=[0,0,0,1,0,0,0] ∧
      [carry (columnSum q W) W,carry (columnSum q W) (W-1),carry (columnSum q W) (W-2),
        carry (columnSum q W) (W-3),carry (columnSum q W) (W-4),
        carry (columnSum q W) (W-5),carry (columnSum q W) (W-6)]=[0,0,1,0,0,0,0] ∧
      [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,
        carry (columnSum r W) 3,carry (columnSum r W) 4,carry (columnSum r W) 5,
        carry (columnSum r W) 6]=[0,0,0,0,0,1,1] ∧
      [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),
        carry (columnSum r W) (W-3),carry (columnSum r W) (W-4),
        carry (columnSum r W) (W-5),carry (columnSum r W) (W-6)]=[0,0,0,0,1,1,u] ∧
      [carry (columnSum s M) 0,carry (columnSum s M) 1,carry (columnSum s M) 2,
        carry (columnSum s M) 3,carry (columnSum s M) 4,carry (columnSum s M) 5,
        carry (columnSum s M) 6]=[0,1,b,1,1,0,v] ∧
      [carry (columnSum s M) M,carry (columnSum s M) (M-1),carry (columnSum s M) (M-2),
        carry (columnSum s M) (M-3),carry (columnSum s M) (M-4),
        carry (columnSum s M) (M-5),carry (columnSum s M) (M-6)]=[1,b,1,0,0,1-u+v,n] ∧
      (b=1 → u=1 ∧ v=0)) := by
  rfl

#print axioms P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthBoundedHistory.refine_supplied_bounded_three_sixth_history
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthBoundedHistory.actual_nine_fourteen_ten_three_sixth_bounded_history
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthBoundedHistory.bounded_three_sixth_history_forget
end P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthBoundedHistory.Audit
