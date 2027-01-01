import P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory
open P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction
set_option autoImplicit false
set_option Elab.async false

example
    (t W c u V : Nat) (d : Nat → Nat)
    (room : 6≤W) (hc : c<2) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,4+9*c,5+9*u,V]) :
    c=0 ∧ u=0 ∧ 1≤V ∧ V≤12 ∧ BZeroIncoming t W V d := by
  exact P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.actual_ten_four_six_positive_fifth_growing t W c u V d room hc hu can word

example
    (t W B : Nat) (d : Nat → Nat) (history : GrowingSixthHistory t W B d) :
    SharedBZeroHistory t W B d := by
  exact P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.refine_supplied_bzero_history t W B d history

example
    (t W B : Nat) (d : Nat → Nat) (room : 6≤W)
    (lower : 1≤B) (upper : B≤8)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,9,5+B]) :
    SharedBZeroHistory t W B d := by
  exact P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.actual_one_five_ten_ten_nine_bzero_history t W B d room lower upper can word

example
    (t W B : Nat) (d : Nat → Nat) (history : SharedBZeroHistory t W B d) :
    GrowingSixthHistory t W B d := by
  exact P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.shared_bzero_history_forget t W B d history

example (t W V : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.BZeroIncoming t W V d ↔
      (∃ e K a b r T n m, Canonical (orbit 196 (t-1)) e K ∧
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
    V=(T+r)%10+(2+9*r+n)%10) := Iff.rfl

example (t W B : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.SharedBZeroHistory t W B d ↔
      (GrowingSixthHistory t W B d ∧
    ∃ e K a b c u v n, 9≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      SixthPorts (columnSum e K) K B a b c u v n ∧ a=0 ∧
      (b=0 → c=0 ∧ u=0 ∧ 1≤B+9*v ∧ B+9*v≤12 ∧
        (4≤B → v=0) ∧ BZeroIncoming (t-1) K (B+9*v) e)) := Iff.rfl

example (q : Nat → Nat) (K a b c u : Nat) :
    P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.FirstFivePorts q K a b c u ↔
      (a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧
    wordPrefix q 5=[10,4+9*a,6+9*b,4+9*c,5+9*u] ∧
    wordPrefix (DecimalDigits.carry q) 6=[0,1,a,b,c,u] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5=[1,a,b,c,u]) := Iff.rfl

example (q : Nat → Nat) (K B a b c u v n : Nat) :
    P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.SixthPorts q K B a b c u v n ↔
      (FirstFivePorts q K a b c u ∧ v<2 ∧ n<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,5+9*u,B+9*v] ∧
    wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,u,v] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,a,b,c,u,v,n] ∧
    (K=9 → B=4 ∧ u=1 ∧ c=v) ∧
    (K=10 → B=5 ∧ u=v) ∧
    (K=11 → (B+9*v)%2=0 ∧ n=u)) := Iff.rfl

example (t W B : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.GrowingSixthHistory t W B d ↔
      (Canonical (orbit 196 t) d W ∧ 6≤W ∧ 1≤B ∧ B≤8 ∧
    wordPrefix (columnSum d W) 6=[1,5,10,10,9,5+B] ∧ 0<t ∧ 10≤W ∧
    ∃ e K a b c u v n, 9≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      SixthPorts (columnSum e K) K B a b c u v n) := Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.actual_ten_four_six_positive_fifth_growing
#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.refine_supplied_bzero_history
#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.actual_one_five_ten_ten_nine_bzero_history
#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.shared_bzero_history_forget
#check P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.BZeroIncoming
#check P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction.SharedBZeroHistory
