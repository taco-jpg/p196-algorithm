import P196.Direct196Overflow.BSixteenEightFourZeroCallerPorts

namespace Direct196Overflow.BSixteenEightFourZeroCallerPortsAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow lowDigit)
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 5≤K)
    (one : carry q K=1)
    (head : wordPrefix q 4=[16,8,4,0])
    (lower : 4≤nextColumns q K 4) (upper : nextColumns q K 4≤9) :
    ((4≤q 4 ∧ q 4≤9) ∨ (13≤q 4 ∧ q 4≤18)) ∧
    (q 4=9 → carry q (K-5)=0) :=
  _root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.growing_sixteen_eight_four_zero_fifth_domain q K ad room one head lower upper

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[15,11,5,9])
    (selected : carry (columnSum d n) (n-4)=1) :
    _root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.FifteenElevenFiveNineSelectedFutureAt t n d :=
  _root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.actual_fifteen_eleven_five_nine_selected_future t n d can head selected

example (t n : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.FifteenElevenFiveNineSelectedFutureAt t n d =
    (Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[15,11,5,9] ∧ 8≤n ∧ 4≤t ∧
  carry (columnSum d n) (n-4)=1 ∧
  ∃ (r : Nat → Nat) (R b : Nat),
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ 3≤t-1 ∧ b<2 ∧
    (R=8 → b=0) ∧ (b=1 → 9≤R) ∧
    (R=9 → columnSum r R 4≤8 ∧ columnSum r R 4%2=0) ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 4=[7,15,12,4+5*b] ∧
    NoOverflow [15,11,5,9] (wordPrefix (columnSum r R) 4) 0 0 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=b ∧ carry (columnSum r R) (R-4)=0 ∧
    SevenColumn.carry (4+5*b) 0=0 ∧
    9=lowDigit (4+5*b) 1+lowDigit (4+5*b) 0 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,b,0,-1,true⟩) ∧
    4≤columnSum r R 4 ∧ columnSum r R 4≤9 ∧
    columnSum d n 4 =
      (columnSum r R 4+b)%10 +
      (columnSum r R 4+carry (columnSum r R) (R-5))%10 ∧
    (b=0 → columnSum r R 4=4 →
      carry (columnSum r R) (R-5)=1 ∧
      columnSum d n 4=9 ∧ carry (columnSum d n) (n-5)=1) ∧
    ∀ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-2)) e K →
      5≤K → K+1=R →
      nextWidth (columnSum e K) K=R →
      (∀ i,i<R → nextColumns (columnSum e K) K i=columnSum r R i) →
      carry (columnSum e K) K=1 →
      wordPrefix (columnSum e K) 4=[16,8,4,0] →
      ((4≤columnSum e K 4 ∧ columnSum e K 4≤9) ∨
       (13≤columnSum e K 4 ∧ columnSum e K 4≤18)) ∧
      (columnSum e K 4=9 → carry (columnSum e K) (K-5)=0)) := rfl

#print axioms _root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.growing_sixteen_eight_four_zero_fifth_domain
#print axioms _root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.actual_fifteen_eleven_five_nine_selected_future
#print axioms _root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.FifteenElevenFiveNineSelectedFutureAt
end Direct196Overflow.BSixteenEightFourZeroCallerPortsAudit
