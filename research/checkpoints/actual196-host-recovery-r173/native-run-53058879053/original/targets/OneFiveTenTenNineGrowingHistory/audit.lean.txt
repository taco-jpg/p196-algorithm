import P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (K B : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (lower : 1≤B) (upper : B≤8)
    (word : wordPrefix (nextColumns q K) 6=[1,5,10,10,9,5+B]) :
    ∃ a b c u v n, 9≤K ∧ SixthPorts q K B a b c u v n := by
  exact P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.supplied_growing_sixth_ports q K B ad room mode lower upper word

example
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,9,V]) :
    10≤W ∧ 5≤V+1 ∧ V≤15 := by
  exact P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.actual_one_five_ten_ten_nine_sixth_bounds t W V d room can word

example
    (t W B : Nat) (d : Nat → Nat) (room : 6≤W)
    (lower : 1≤B) (upper : B≤8)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,9,5+B]) :
    GrowingSixthHistory t W B d := by
  exact P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.actual_one_five_ten_ten_nine_growing_history t W B d room lower upper can word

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

example (n : Nat) (d : Nat → Nat) (L : Nat) :
    DecimalDigits.Canonical n d L ↔
      (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := Iff.rfl

example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
      (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.supplied_growing_sixth_ports
#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.actual_one_five_ten_ten_nine_sixth_bounds
#print axioms P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.actual_one_five_ten_ten_nine_growing_history
#check P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.FirstFivePorts
#check P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.SixthPorts
#check P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.GrowingSixthHistory
