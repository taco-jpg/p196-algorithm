import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier

/-! SOURCE_ONLY_UNCOMPILED. The actual zero-sixth fourth-three family.
The prior full first-four frontier is reused on its SAME witnesses.
The extra fifth cell excludes its third growing arm. No occurrence,
whole-family exclusion, closed cycle, or P196 resolution is asserted. -/
namespace P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthHistory
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "threePrior[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem first_pair
    (u A B L5 H5 L6 H6 : Nat) (hu : u<2)
    (c4 : threePrior[NgCell] A 1 1 (10-u) L5 H5)
    (c5 : threePrior[NgCell] B L5 H5 (9+u) L6 H6) :
    A=14 ∧ B=14-10*u ∧ L5=1 ∧ H5=1-u ∧ L6=1-u ∧ H6=u := by
  obtain ⟨aBound,l5Bound,h5Bound,aLow,aHigh,aEmit⟩ := c4
  obtain ⟨bBound,l6Bound,h6Bound,bLow,bHigh,bEmit⟩ := c5
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> omega

private theorem second_pair
    (u A B L5 H5 L6 H6 : Nat) (hu : u<2)
    (c4 : threePrior[NgCell] A 0 0 14 L5 H5)
    (c5 : threePrior[NgCell] B L5 H5 (14-10*u) L6 H6) :
    A=7 ∧ B=7-5*u ∧ L5=0 ∧ H5=0 ∧ L6=0 ∧ H6=0 := by
  obtain ⟨aBound,l5Bound,h5Bound,aLow,aHigh,aEmit⟩ := c4
  obtain ⟨bBound,l6Bound,h6Bound,bLow,bHigh,bEmit⟩ := c5
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> omega

private theorem third_pair
    (u A B L5 H5 L6 H6 : Nat) (hu : u<2)
    (c4 : threePrior[NgCell] A 0 1 7 L5 H5)
    (c5 : threePrior[NgCell] B L5 H5 (7-5*u) L6 H6) :
    A=13 ∧ B=13-3*u ∧ L5=1 ∧ H5=1 ∧ L6=1 ∧ H6=u := by
  obtain ⟨aBound,l5Bound,h5Bound,aLow,aHigh,aEmit⟩ := c4
  obtain ⟨bBound,l6Bound,h6Bound,bLow,bHigh,bEmit⟩ := c5
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> omega

private theorem final_growing_pair
    (u A B H5 H6 : Nat) (hu : u<2)
    (aBound : A≤18) (bBound : B≤18) (h5Bound : H5≤1) (h6Bound : H6≤1)
    (reverse4 : 0=(A+H5)/10)
    (emission4 : 13=(A+1)%10+9)
    (reverse5 : H5=(B+H6)/10)
    (emission5 : 13-3*u=B%10+(A+H5)%10) :
    ∃ v, v≤1 ∧ v≤u ∧ A=3 ∧ B=9-2*u+9*v ∧
      B/10=v ∧ H5=1-u+v ∧ (u=0 → H6=1) := by
  have aThree : A=3 := by omega
  rw [aThree] at emission5
  rcases (show u=0 ∨ u=1 by omega) with uZero | uOne
  · have selected : B=9 ∧ H5=1 ∧ H6=1 := by
      rw [uZero] at emission5
      omega
    refine ⟨0,by decide,by omega,aThree,?_,?_,?_,?_⟩
    all_goals omega
  · have selected : B=7+9*H5 := by
      rw [uOne] at emission5
      rcases (show H5=0 ∨ H5=1 by omega) with hZero | hOne <;> omega
    refine ⟨H5,h5Bound,by omega,aThree,?_,?_,?_,?_⟩
    all_goals omega

def OriginalThreeHistory (k W : Nat) (d : Nat → Nat) : Prop :=
    14 ≤ k ∧ 10 ≤ W ∧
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
              [1,z,1,0,0]))

def ThreeSixthEarlierHistory (t W u : Nat) (d : Nat → Nat) : Prop :=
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
        carry (columnSum s M) (M-5),carry (columnSum s M) (M-6)]=[1,b,1,0,0,1-u+v,n]

end P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthHistory
