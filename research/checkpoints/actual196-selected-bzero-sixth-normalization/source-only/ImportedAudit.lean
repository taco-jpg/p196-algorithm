import P196.Actual196NongrowthAdjacency.SelectedBZeroSixthNormalization
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction
open P196.Actual196NongrowthAdjacency.SelectedBZeroSixthNormalization
set_option autoImplicit false
set_option Elab.async false

example
    (t W B : Nat) (d : Nat → Nat) (selected : B=5 ∨ B=6)
    (history : BZeroIncoming t W B d) :
    SelectedBZeroIncoming t W B d :=
  P196.Actual196NongrowthAdjacency.SelectedBZeroSixthNormalization.refine_selected_bzero_incoming t W B d selected history

#print axioms P196.Actual196NongrowthAdjacency.SelectedBZeroSixthNormalization.refine_selected_bzero_incoming

example
    (t W c u B : Nat) (d : Nat → Nat)
    (room : 6≤W) (hc : c<2) (hu : u<2) (selected : B=5 ∨ B=6)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,4+9*c,5+9*u,B]) :
    c=0 ∧ u=0 ∧ 1≤B ∧ B≤12 ∧ SelectedBZeroIncoming t W B d :=
  P196.Actual196NongrowthAdjacency.SelectedBZeroSixthNormalization.actual_selected_bzero_incoming t W c u B d room hc hu selected can word

#print axioms P196.Actual196NongrowthAdjacency.SelectedBZeroSixthNormalization.actual_selected_bzero_incoming

example (t W B : Nat) (d : Nat → Nat) :
    SelectedBZeroIncoming t W B d = (BZeroIncoming t W B d ∧
    ∃ e K a b r T n m, Canonical (orbit 196 (t-1)) e K ∧
      6≤K ∧ K+1=W ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      a<2 ∧ b<2 ∧ r<2 ∧ T<19 ∧ n<2 ∧ m<2 ∧
      wordPrefix (columnSum e K) 6=[9,14,1+9*a,3+9*b,2+9*r,T] ∧
      wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,0,1,a,b,r,(T+r)/10] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 7=
        [1,1,a,b,r,n,m] ∧
      n=DecimalDigits.carry (columnSum e K) (K-5) ∧
      m=DecimalDigits.carry (columnSum e K) (K-6) ∧
      (T+m)/10=n ∧
      B=(T+r)%10+(2+9*r+n)%10 ∧ T+2=B+9*n) := rfl

example (t W V : Nat) (d : Nat → Nat) :
    BZeroIncoming t W V d = (∃ e K a b r T n m, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ K+1=W ∧ nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ r<2 ∧ T<19 ∧ n<2 ∧ m<2 ∧
    wordPrefix (columnSum e K) 6=[9,14,1+9*a,3+9*b,2+9*r,T] ∧
    wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,0,1,a,b,r,(T+r)/10] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 7=
      [1,1,a,b,r,n,m] ∧
    n=DecimalDigits.carry (columnSum e K) (K-5) ∧
    m=DecimalDigits.carry (columnSum e K) (K-6) ∧
    (T+m)/10=n ∧
    V=(T+r)%10+(2+9*r+n)%10) := rfl
