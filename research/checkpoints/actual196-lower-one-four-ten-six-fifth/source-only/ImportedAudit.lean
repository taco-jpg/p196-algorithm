import P196.Actual196NongrowthAdjacency.H59994LowerOneFourTenSixFifth
open P196 Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open P196.Actual196TwoFourteenOuterOneZero
open P196.Actual196NongrowthAdjacency.H59994LowerOneFourTenSixFifth
set_option autoImplicit false
set_option Elab.async false

example (t L z : Nat) (d : Nat → Nat)  : P196.Actual196NongrowthAdjacency.H59994LowerOneFourTenSixFifth.FifthHistory t L z d = (
  ∃ (e : Nat → Nat) (K p : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 8≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧ p<2 ∧
    wordPrefix (columnSum e K) 4=[10,3+9*p,16,9] ∧
    NineSixteenContinuationPorts (columnSum e K) K 1 p 1 1 p 1 0 0 ∧
    9≤K ∧ wordPrefix (columnSum e K) 5=[10,3+9*p,16,9,z] ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    (z=1 → 10≤K ∧ 11≤L) ∧
    ∃ (f : Nat → Nat) (J b : Nat),
      Canonical (orbit 196 ((t-1)-1)) f J ∧ J=K ∧
      nextWidth (columnSum f J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f J) J=0 ∧
      NoOverflow [10,3+9*p,16,9] (wordPrefix (columnSum f J) 4) 0 0 ∧
      b<2 ∧ (p=1 → b=0) ∧
      wordPrefix (columnSum f J) 4=[5,1+5*p,18-10*p,4+5*b] ∧
      NineSixteenContinuationPorts (columnSum f J) J 0 0 (1-p) b 0 (1-p) 0 p ∧
      wordPrefix (columnSum f J) 5=[5,1+5*p,18-10*p,4+5*b,10*p] ∧
      ((p=0 ∧ columnSum f J 4=0 ∧ b+DecimalDigits.carry (columnSum f J) (J-5)=z) ∨
       (p=1 ∧ columnSum f J 4=10 ∧ DecimalDigits.carry (columnSum f J) (J-5)=z))) := rfl

example
    (q : Nat → Nat) (K l1 l2 l3 l4 r1 r2 r3 r4 : Nat)  : P196.Actual196TwoFourteenOuterOneZero.NineSixteenContinuationPorts q K l1 l2 l3 l4 r1 r2 r3 r4 = (
  DecimalDigits.carry q 1 = l1 ∧
    DecimalDigits.carry q 2 = l2 ∧
    DecimalDigits.carry q 3 = l3 ∧
    DecimalDigits.carry q 4 = l4 ∧
    DecimalDigits.carry q (K-1) = r1 ∧
    DecimalDigits.carry q (K-2) = r2 ∧
    DecimalDigits.carry q (K-3) = r3 ∧
    DecimalDigits.carry q (K-4) = r4 ∧
    SevenColumn.carry (q 3) r4 = r3) := rfl

example (t L p : Nat) (d : Nat → Nat)  : P196.Actual196TwoFourteenOuterOneZero.TenThreeSixteenPreviousHistory t L p d = (
  wordPrefix (columnSum d L) 4 = [10,3+9*p,16,9] ∧ 8 ≤ L ∧
    ∃ e K b, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [10,3+9*p,16,9] (wordPrefix (columnSum e K) 4) 0 0 ∧
      b < 2 ∧ (p = 1 → b = 0) ∧
      wordPrefix (columnSum e K) 4 = [5,1+5*p,18-10*p,4+5*b] ∧
      NineSixteenContinuationPorts (columnSum e K) K 0 0 (1-p) b 0 (1-p) 0 p) := rfl

example
    (t L z : Nat) (d : Nat → Nat) (history : FifthHistory t L z d) :
    ∃ e K p, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 8≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ p<2 ∧
      wordPrefix (columnSum e K) 4=[10,3+9*p,16,9] ∧
      NineSixteenContinuationPorts (columnSum e K) K 1 p 1 1 p 1 0 0 ∧
      TenThreeSixteenPreviousHistory (t-1) K p e :=
  P196.Actual196NongrowthAdjacency.H59994LowerOneFourTenSixFifth.fifth_history_forget t L z d history
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerOneFourTenSixFifth.fifth_history_forget

example
    (t L z : Nat) (d : Nat → Nat) (zbit : z<2) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,4,10,6,10+z]) :
    FifthHistory t L z d :=
  P196.Actual196NongrowthAdjacency.H59994LowerOneFourTenSixFifth.actual_one_four_ten_six_small_fifth_history t L z d zbit room can word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerOneFourTenSixFifth.actual_one_four_ten_six_small_fifth_history

