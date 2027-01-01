import P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent (PreviousColumnRow)
open P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (image : wordPrefix (nextColumns q K) 6=[2,10,15,16,11,2]) :
    ∃ a b c w z m, ThirdGrowingPorts q K a b c w z m := by
  exact P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory.growing_two_ten_fifteen_sixteen_eleven_two_profile q K ad room mode image

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[2,10,15,16,11,2]) :
    ∃ g K b c w z m, ActualThirdGrowingHistory t W d g K b c w z m := by
  exact P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory.actual_two_ten_fifteen_sixteen_eleven_two_growing_history t W d room can word

example
    (t W n : Nat) (d e : Nat → Nat) (K : Nat)
    (room : 6≤W) (nBit : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,3,5,9,7,12+n])
    (previous : PreviousColumnRow t W d e K 0) :
    ∃ f J g L b c w z m,
      HighSixthNongrowingHistory t W n d e K f J g L b c w z m := by
  exact P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory.refine_supplied_nongrowing t W n d e K room nBit can word previous

example (q : Nat → Nat) (K n : Nat) :
    FirstNongrowingPorts q K n ↔
    (Admissible K q ∧ DecimalDigits.carry q K=0 ∧ n<2 ∧
  wordPrefix (nextColumns q K) 6=[10,3,5,9,7,12+n] ∧
  wordPrefix q 6=[5,1,12,14,3,6] ∧
  wordPrefix (DecimalDigits.carry q) 7=[0,0,0,1,1,0,0] ∧
  wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[0,0,1,1,0,0,n] ∧
  NoOverflow [10,3,5,9,7,12+n] (wordPrefix q 6) 0 0) := by
  rfl

example (q : Nat → Nat) (K : Nat) :
    SecondNongrowingPorts q K ↔
    (Admissible K q ∧ DecimalDigits.carry q K=0 ∧
  wordPrefix (nextColumns q K) 6=[5,1,12,14,3,6] ∧
  wordPrefix q 6=[2,10,15,16,11,2] ∧
  wordPrefix (DecimalDigits.carry q) 7=[0,0,1,1,1,1,0] ∧
  wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[0,1,1,1,1,0,1] ∧
  NoOverflow [5,1,12,14,3,6] (wordPrefix q 6) 0 0) := by
  rfl

example
    (q : Nat → Nat) (K a b c w z m : Nat) :
    ThirdGrowingPorts q K a b c w z m ↔
    (Admissible K q ∧ 6≤K ∧ DecimalDigits.carry q K=1 ∧
  a<2 ∧ b<2 ∧ c<2 ∧ w<2 ∧ z<2 ∧ m<2 ∧
  wordPrefix (nextColumns q K) 6=[2,10,15,16,11,2] ∧
  wordPrefix q 6=[11,8+9*a,7+9*b,9+9*c,2+9*w,9*z] ∧
  wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,w,z] ∧
  wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,a,b,c,w,z,m] ∧
  (c=0 → b=0 ∧ w=0) ∧ z≤w ∧ SevenColumn.carry (9*z) m=z ∧
  OverflowTail [10,15,16,11,2] (segment q 1 5) 11 1 1) := by
  rfl

example
    (t W : Nat) (d g : Nat → Nat) (K b c w z m : Nat) :
    ActualThirdGrowingHistory t W d g K b c w z m ↔
    ((Canonical (orbit 196 (t-1)) g K ∧ nextWidth (columnSum g K) K = W ∧
    (∀ i, i < W → nextColumns (columnSum g K) K i = columnSum d W i) ∧
    DecimalDigits.carry (columnSum g K) K = 1) ∧
  Canonical (orbit 196 t) d W ∧ 12≤W ∧
  wordPrefix (columnSum d W) 6=[2,10,15,16,11,2] ∧
  K+1=W ∧ 11≤K ∧
  (Admissible K (columnSum g K) ∧ 6≤K ∧ DecimalDigits.carry (columnSum g K) K=1 ∧
  0<2 ∧ b<2 ∧ c<2 ∧ w<2 ∧ z<2 ∧ m<2 ∧
  wordPrefix (nextColumns (columnSum g K) K) 6=[2,10,15,16,11,2] ∧
  wordPrefix (columnSum g K) 6=[11,8+9*0,7+9*b,9+9*c,2+9*w,9*z] ∧
  wordPrefix (DecimalDigits.carry (columnSum g K)) 7=[0,1,0,b,c,w,z] ∧
  wordPrefix (fun i => DecimalDigits.carry (columnSum g K) (K-i)) 7=[1,0,b,c,w,z,m] ∧
  (c=0 → b=0 ∧ w=0) ∧ z≤w ∧ SevenColumn.carry (9*z) m=z ∧
  OverflowTail [10,15,16,11,2] (segment (columnSum g K) 1 5) 11 1 1) ∧
  (K=11 → z=0 ∧ m=w)) := by
  rfl

example
    (t W n : Nat) (d e : Nat → Nat) (K : Nat)
    (f : Nat → Nat) (J : Nat) (g : Nat → Nat) (L b c w z m : Nat) :
    HighSixthNongrowingHistory t W n d e K f J g L b c w z m ↔
    ((Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = W ∧
    (∀ i, i < W → nextColumns (columnSum e K) K i = columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K = 0) ∧
  Canonical (orbit 196 t) d W ∧ 12≤W ∧ n<2 ∧
  wordPrefix (columnSum d W) 6=[10,3,5,9,7,12+n] ∧
  K=W ∧ (Admissible K (columnSum e K) ∧ DecimalDigits.carry (columnSum e K) K=0 ∧ n<2 ∧
  wordPrefix (nextColumns (columnSum e K) K) 6=[10,3,5,9,7,12+n] ∧
  wordPrefix (columnSum e K) 6=[5,1,12,14,3,6] ∧
  wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,0,0,1,1,0,0] ∧
  wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 7=[0,0,1,1,0,0,n] ∧
  NoOverflow [10,3,5,9,7,12+n] (wordPrefix (columnSum e K) 6) 0 0) ∧
  (Canonical (orbit 196 ((t-1)-1)) f J ∧ nextWidth (columnSum f J) J = K ∧
    (∀ i, i < K → nextColumns (columnSum f J) J i = columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J = 0) ∧ J=K ∧
  (Admissible J (columnSum f J) ∧ DecimalDigits.carry (columnSum f J) J=0 ∧
  wordPrefix (nextColumns (columnSum f J) J) 6=[5,1,12,14,3,6] ∧
  wordPrefix (columnSum f J) 6=[2,10,15,16,11,2] ∧
  wordPrefix (DecimalDigits.carry (columnSum f J)) 7=[0,0,1,1,1,1,0] ∧
  wordPrefix (fun i => DecimalDigits.carry (columnSum f J) (J-i)) 7=[0,1,1,1,1,0,1] ∧
  NoOverflow [5,1,12,14,3,6] (wordPrefix (columnSum f J) 6) 0 0) ∧
  ((Canonical (orbit 196 (((t-1)-1)-1)) g L ∧ nextWidth (columnSum g L) L = J ∧
    (∀ i, i < J → nextColumns (columnSum g L) L i = columnSum f J i) ∧
    DecimalDigits.carry (columnSum g L) L = 1) ∧
  Canonical (orbit 196 ((t-1)-1)) f J ∧ 12≤J ∧
  wordPrefix (columnSum f J) 6=[2,10,15,16,11,2] ∧
  L+1=J ∧ 11≤L ∧
  (Admissible L (columnSum g L) ∧ 6≤L ∧ DecimalDigits.carry (columnSum g L) L=1 ∧
  0<2 ∧ b<2 ∧ c<2 ∧ w<2 ∧ z<2 ∧ m<2 ∧
  wordPrefix (nextColumns (columnSum g L) L) 6=[2,10,15,16,11,2] ∧
  wordPrefix (columnSum g L) 6=[11,8+9*0,7+9*b,9+9*c,2+9*w,9*z] ∧
  wordPrefix (DecimalDigits.carry (columnSum g L)) 7=[0,1,0,b,c,w,z] ∧
  wordPrefix (fun i => DecimalDigits.carry (columnSum g L) (L-i)) 7=[1,0,b,c,w,z,m] ∧
  (c=0 → b=0 ∧ w=0) ∧ z≤w ∧ SevenColumn.carry (9*z) m=z ∧
  OverflowTail [10,15,16,11,2] (segment (columnSum g L) 1 5) 11 1 1) ∧
  (L=11 → z=0 ∧ m=w))) := by
  rfl

example (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by
  rfl

example (x lo hi y a b : Nat) :
    uHighNgCell[NgCell] x lo hi y a b ↔
    (x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b) := by
  rfl

#print axioms P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory.growing_two_ten_fifteen_sixteen_eleven_two_profile
#print axioms P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory.actual_two_ten_fifteen_sixteen_eleven_two_growing_history
#print axioms P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory.refine_supplied_nongrowing
