import P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterOneZero
open P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory
set_option autoImplicit false
set_option Elab.async false

example (t L p e : Nat) (d : Nat → Nat)  : P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory.SmallFifthHistory t L p e d = (
  FiveFamilyActualHistory t L p e d ∧
  wordPrefix (columnSum d L) 5=[5,1+5*p,18-10*p,4+5*e,10*p] ∧ e=0 ∧
  p < 2 ∧ e < 2 ∧ (p = 1 → e = 0) ∧
    wordPrefix (columnSum d L) 4 = [5,1+5*p,18-10*p,4+5*e] ∧ 5 ≤ L ∧
    ∃ f g h K J M a b c n,
      Canonical (orbit 196 (t-1)) f K ∧ K = L ∧
      nextWidth (columnSum f K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum f K) K = 0 ∧
      NoOverflow [5,1+5*p,18-10*p,4+5*e] (wordPrefix (columnSum f K) 4) 0 0 ∧
      wordPrefix (columnSum f K) 4 = [2,10+3*p,18-15*p,11+3*e+p] ∧
      NineSixteenContinuationPorts (columnSum f K) K 0 1 (1-p) 1 1 (1-p) 1 (1-e-p) ∧
      Canonical (orbit 196 (t-2)) g J ∧ J = K ∧
      nextWidth (columnSum g J) J = K ∧
      (∀ i, i < K → nextColumns (columnSum g J) J i = columnSum f K i) ∧
      DecimalDigits.carry (columnSum g J) J = 0 ∧
      NoOverflow [2,10+3*p,18-15*p,11+3*e+p] (wordPrefix (columnSum g J) 4) 0 0 ∧
      wordPrefix (columnSum g J) 4 = [1,5+p,9+2*p,5+2*e+10*p] ∧
      NineSixteenContinuationPorts (columnSum g J) J 0 0 p p 0 p p (1-e) ∧
      Canonical (orbit 196 (t-3)) h M ∧ M+1 = J ∧ 4 ≤ M ∧
      nextWidth (columnSum h M) M = J ∧
      (∀ i, i < J → nextColumns (columnSum h M) M i = columnSum g J i) ∧
      DecimalDigits.carry (columnSum h M) M = 1 ∧
      a < 2 ∧ b < 2 ∧ c < 2 ∧ n < 2 ∧
      (p = 1 → b ≤ c) ∧ (p = 0 → e = 0 → c = 1 → b = 1) ∧
      wordPrefix (columnSum h M) 4 = [10,4+p+9*a,5+p+9*b,2*e+9*p+9*c] ∧
      NineSixteenContinuationPorts (columnSum h M) M 1 a b c a b c n ∧
      wordPrefix (columnSum f K) 5=[2,10+3*p,18-15*p,11+p,9-5*p] ∧
      DecimalDigits.carry (columnSum f K) (K-5)=1 ∧
      wordPrefix (columnSum g J) 5=[1,5+p,9+2*p,5+10*p,9+2*p] ∧
      DecimalDigits.carry (columnSum g J) (J-5)=1 ∧
      wordPrefix (columnSum h M) 5=[10,4+p+9*a,5+p+9*b,9*p+9*c,9-7*p+9*n] ∧
      DecimalDigits.carry (columnSum h M) 5=n ∧
      M≠8 ∧ (9≤L → 10≤L) ∧ (L=10 → n=1-p)) := rfl

example (t L p e : Nat) (d : Nat → Nat)  : Actual196TwoFourteenOuterOneZero.FiveFamilyActualHistory t L p e d = (
  p < 2 ∧ e < 2 ∧ (p = 1 → e = 0) ∧
    wordPrefix (columnSum d L) 4 = [5,1+5*p,18-10*p,4+5*e] ∧ 5 ≤ L ∧
    ∃ f g h K J M a b c n,
      Canonical (orbit 196 (t-1)) f K ∧ K = L ∧
      nextWidth (columnSum f K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum f K) K = 0 ∧
      NoOverflow [5,1+5*p,18-10*p,4+5*e] (wordPrefix (columnSum f K) 4) 0 0 ∧
      wordPrefix (columnSum f K) 4 = [2,10+3*p,18-15*p,11+3*e+p] ∧
      NineSixteenContinuationPorts (columnSum f K) K 0 1 (1-p) 1 1 (1-p) 1 (1-e-p) ∧
      Canonical (orbit 196 (t-2)) g J ∧ J = K ∧
      nextWidth (columnSum g J) J = K ∧
      (∀ i, i < K → nextColumns (columnSum g J) J i = columnSum f K i) ∧
      DecimalDigits.carry (columnSum g J) J = 0 ∧
      NoOverflow [2,10+3*p,18-15*p,11+3*e+p] (wordPrefix (columnSum g J) 4) 0 0 ∧
      wordPrefix (columnSum g J) 4 = [1,5+p,9+2*p,5+2*e+10*p] ∧
      NineSixteenContinuationPorts (columnSum g J) J 0 0 p p 0 p p (1-e) ∧
      Canonical (orbit 196 (t-3)) h M ∧ M+1 = J ∧ 4 ≤ M ∧
      nextWidth (columnSum h M) M = J ∧
      (∀ i, i < J → nextColumns (columnSum h M) M i = columnSum g J i) ∧
      DecimalDigits.carry (columnSum h M) M = 1 ∧
      a < 2 ∧ b < 2 ∧ c < 2 ∧ n < 2 ∧
      (p = 1 → b ≤ c) ∧ (p = 0 → e = 0 → c = 1 → b = 1) ∧
      wordPrefix (columnSum h M) 4 = [10,4+p+9*a,5+p+9*b,2*e+9*p+9*c] ∧
      NineSixteenContinuationPorts (columnSum h M) M 1 a b c a b c n) := rfl

example
    (q : Nat → Nat) (K l1 l2 l3 l4 r1 r2 r3 r4 : Nat)  : Actual196TwoFourteenOuterOneZero.NineSixteenContinuationPorts q K l1 l2 l3 l4 r1 r2 r3 r4 = (
  DecimalDigits.carry q 1 = l1 ∧
    DecimalDigits.carry q 2 = l2 ∧
    DecimalDigits.carry q 3 = l3 ∧
    DecimalDigits.carry q 4 = l4 ∧
    DecimalDigits.carry q (K-1) = r1 ∧
    DecimalDigits.carry q (K-2) = r2 ∧
    DecimalDigits.carry q (K-3) = r3 ∧
    DecimalDigits.carry q (K-4) = r4 ∧
    SevenColumn.carry (q 3) r4 = r3) := rfl

example
    (t L p e : Nat) (d : Nat → Nat) (history : SmallFifthHistory t L p e d) :
    FiveFamilyActualHistory t L p e d :=
  P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory.small_fifth_forget t L p e d history
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory.small_fifth_forget

example
    (t L p e : Nat) (d : Nat → Nat) (room : 6≤L)
    (word : wordPrefix (columnSum d L) 5=[5,1+5*p,18-10*p,4+5*e,10*p])
    (history : FiveFamilyActualHistory t L p e d) :
    SmallFifthHistory t L p e d :=
  P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory.refine_supplied_small_fifth t L p e d room word history
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory.refine_supplied_small_fifth

example
    (t L p e : Nat) (d : Nat → Nat)
    (pbit : p<2) (ebit : e<2) (relation : p=1 → e=0) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[5,1+5*p,18-10*p,4+5*e,10*p]) :
    SmallFifthHistory t L p e d :=
  P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory.actual_five_family_small_fifth_history t L p e d pbit ebit relation room can word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory.actual_five_family_small_fifth_history

