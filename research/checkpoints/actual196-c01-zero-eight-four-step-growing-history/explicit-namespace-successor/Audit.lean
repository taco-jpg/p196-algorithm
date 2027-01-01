import P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory
open SevenColumn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory
open P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory
open P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W r : Nat) (d : Nat → Nat)
    (history : ZeroEightThreeStepHistory t W r d) :
    ZeroEightFourStepGrowingHistory t W r d := by
  exact P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory.refine_zero_eight_four_step_growing_history t W r d history

example
    (t W r : Nat) (d : Nat → Nat) (room : 6≤W) (hr : r<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,8,0,6+9*r]) :
    ZeroEightFourStepGrowingHistory t W r d := by
  exact P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory.actual_zero_eight_four_step_growing_history t W r d room hr can word

example (t W r : Nat) (d : Nat → Nat) :
    ZeroEightFourStepGrowingHistory t W r d = (
ZeroEightThreeStepHistory t W r d ∧ 10≤W ∧
  ∃ a A b B c C,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[5,2,3,4,0,3+4*r] ∧
    NoOverflow [10,4,6,8,0,6+9*r] (wordPrefix (columnSum a A) 6) 0 0 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,11,1,2,0,1+2*r] ∧
    NoOverflow [5,2,3,4,0,3+4*r] (wordPrefix (columnSum b B) 6) 0 0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,5,10,10,9,10+r] ∧
    NoOverflow [2,11,1,2,0,1+2*r] (wordPrefix (columnSum c C) 6) 0 0 ∧
    GrowingSixthHistory (((t-1)-1)-1) C (5+r) c
    ) := rfl

example (t W r : Nat) (d : Nat → Nat) :
    ZeroEightThreeStepHistory t W r d = (
Canonical (orbit 196 t) d W ∧ r<2 ∧
  wordPrefix (columnSum d W) 6=[10,4,6,8,0,6+9*r] ∧
  7≤W ∧ 4≤t ∧
  ∃ a A b B c C,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[5,2,3,4,0,3+4*r] ∧
    NoOverflow [10,4,6,8,0,6+9*r] (wordPrefix (columnSum a A) 6) 0 0 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,11,1,2,0,1+2*r] ∧
    NoOverflow [5,2,3,4,0,3+4*r] (wordPrefix (columnSum b B) 6) 0 0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,5,10,10,9,10+r] ∧
    NoOverflow [2,11,1,2,0,1+2*r] (wordPrefix (columnSum c C) 6) 0 0
    ) := rfl

example (q : Nat → Nat) (K a b c u : Nat) :
    FirstFivePorts q K a b c u = (
a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧
    wordPrefix q 5=[10,4+9*a,6+9*b,4+9*c,5+9*u] ∧
    wordPrefix (DecimalDigits.carry q) 6=[0,1,a,b,c,u] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5=[1,a,b,c,u]
    ) := rfl

example (q : Nat → Nat) (K B a b c u v n : Nat) :
    SixthPorts q K B a b c u v n = (
FirstFivePorts q K a b c u ∧ v<2 ∧ n<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,5+9*u,B+9*v] ∧
    wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,u,v] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,a,b,c,u,v,n] ∧
    (K=9 → B=4 ∧ u=1 ∧ c=v) ∧
    (K=10 → B=5 ∧ u=v) ∧
    (K=11 → (B+9*v)%2=0 ∧ n=u)
    ) := rfl

example (t W B : Nat) (d : Nat → Nat) :
    GrowingSixthHistory t W B d = (
Canonical (orbit 196 t) d W ∧ 6≤W ∧ 1≤B ∧ B≤8 ∧
    wordPrefix (columnSum d W) 6=[1,5,10,10,9,5+B] ∧ 0<t ∧ 10≤W ∧
    ∃ e K a b c u v n, 9≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      SixthPorts (columnSum e K) K B a b c u v n
    ) := rfl

example (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    PreviousColumnRow t L d e K mode = (
Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode
    ) := rfl

#print axioms P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory.refine_zero_eight_four_step_growing_history
#print axioms P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory.actual_zero_eight_four_step_growing_history
