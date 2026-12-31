import P196.Direct196Overflow.BSixEightSevenFifteenCallerPorts
namespace Direct196Overflow.BSixEightSevenFifteenCallerPortsAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (OverflowTail)
set_option autoImplicit false
set_option Elab.async false

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[6,8,7,15]) :
    _root_.Direct196Overflow.BSixEightSevenFifteenCallerPorts.SixEightSevenFifteenCallerPortsHistory t n d :=
  _root_.Direct196Overflow.BSixEightSevenFifteenCallerPorts.actual_six_eight_seven_fifteen_caller_ports t n d can head

example (t n : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BSixEightSevenFifteenCallerPorts.SixEightSevenFifteenCallerPortsHistory t n d =
    (  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[6,8,7] ∧
  6≤n ∧ 2≤t ∧ columnSum d n 3≤15 ∧
  wordPrefix (columnSum d n) 4=[6,8,7,15] ∧ 10≤n ∧ 4≤t ∧
  ∃ r R,
    (Canonical (orbit 196 (t-1)) r R ∧
    Admissible R (columnSum r R) ∧ 5≤R ∧ R+1=n ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    columnSum r R 0=15 ∧
    OverflowTail [8,7,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1 ∧
    ∃ a b, a<2 ∧ b<2 ∧ (a=1 ∨ b=1) ∧
      wordPrefix (columnSum r R) 3=[15,2+9*a,5+9*b] ∧
      carry (columnSum r R) 1=1 ∧
      carry (columnSum r R) 2=a ∧
      carry (columnSum r R) 3=b ∧
      a=1 ∧ b=0 ∧ 9≤R ∧ 3≤t-1 ∧
      wordPrefix (columnSum r R) 4=[15,11,5,9] ∧
      carry (columnSum r R) (R-1)=1 ∧
      carry (columnSum r R) (R-2)=0 ∧
      carry (columnSum r R) (R-3)=1 ∧
      carry (columnSum r R) 4=0 ∧
      carry (columnSum r R) (R-4)=1 ∧
      actualState R (columnSum r R) 1=⟨1,1,1,6,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,0,1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,0,1,6,true⟩ ∧
      actualState R (columnSum r R) 4=⟨1,0,1,0,true⟩ ∧
      ((R=9 ∨ R=10) → 10≤columnSum r R 4) ∧
      (R=9 → columnSum r R 4%2=0)) ∧
    _root_.Direct196Overflow.BSixteenEightFourZeroCallerPorts.FifteenElevenFiveNineSelectedFutureAt
      (t-1) R r) := rfl

#print axioms _root_.Direct196Overflow.BSixEightSevenFifteenCallerPorts.actual_six_eight_seven_fifteen_caller_ports
#print axioms _root_.Direct196Overflow.BSixEightSevenFifteenCallerPorts.SixEightSevenFifteenCallerPortsHistory
end Direct196Overflow.BSixEightSevenFifteenCallerPortsAudit
