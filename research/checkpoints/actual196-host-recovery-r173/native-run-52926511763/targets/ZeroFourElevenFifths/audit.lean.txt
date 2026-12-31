import P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths
set_option autoImplicit false
set_option Elab.async false

example (s W m u : Nat) (d : Nat → Nat) :
    FifthHistory s W m u d =
  (∃ e K f H w g N v,
    SuppliedAZeroHistory (s+7) (W+3) W 0 0 0 1 u K H N w v d e f g ∧
    AZeroFourthPorts 0 0 0 1 K H N v e f g ∧
    columnSum e K 4=2+m+4*u ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=u ∧
    columnSum f H 4=1+2*u ∧
    DecimalDigits.carry (columnSum f H) 5=0 ∧
    DecimalDigits.carry (columnSum f H) (H-5)=m ∧
    columnSum g N 4=10+u ∧
    DecimalDigits.carry (columnSum g N) 5=1 ∧
    DecimalDigits.carry (columnSum g N) (N-5)=0 ∧
    w=2 ∧ v=10 ∧ 10≤W) := by
  rfl

example
    (q : Nat → Nat) (K v a b : Nat)
    (ad : Admissible K q) (hK : 5 ≤ K)
    (mode : DecimalDigits.carry q K = 0)
    (lower4 : DecimalDigits.carry q 4 = a)
    (upper4 : DecimalDigits.carry q (K-4) = b)
    (output : nextColumns q K 4 = v)
    (hv : 1 ≤ v) (hV : v ≤ 17) (hne : v ≠ 9) (ha : a<2) :
    q 4 = 10*b+(v-a)/2 ∧
      DecimalDigits.carry q (K-5) = (v-a)%2 ∧
      DecimalDigits.carry q 5 = b := by
  exact earlierFifthPrivate[supplied_nongrowing_fifth] q K v a b ad hK mode lower4 upper4 output hv hV hne ha

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths.fifth_history_preserves_fourth_history
example
    (s W m u : Nat) (d : Nat → Nat) (history : FifthHistory s W m u d) :
    AZeroFourthHistory (s+7) (W+3) W 0 0 0 1 u d := by
  exact P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths.fifth_history_preserves_fourth_history s W m u d history

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths.refine_supplied_zero_four_eleven_fifths
example
    (s W m u : Nat) (d : Nat → Nat) (hm : m<2)
    (word : wordPrefix (columnSum d W) 5=[12,7,4,11,4+2*m+9*u])
    (history : AZeroFourthHistory (s+7) (W+3) W 0 0 0 1 u d) :
    AZeroFourthHistory (s+7) (W+3) W 0 0 0 1 u d ∧ FifthHistory s W m u d := by
  exact P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths.refine_supplied_zero_four_eleven_fifths s W m u d hm word history

