import P196.Boundaries.Seam152.CarrySeparation.TerminalPrefixConstruct

namespace N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure State7 where
  five : JointState
  p5 : Port
  p6 : Port
  deriving DecidableEq, Repr

structure Linked7 (s : State7) (A B C D E F G H : List Nat) : Prop where
  path : CompletePath s.five A B C D E F
  b5 : ∀ x∈F,x≤18
  b6 : ∀ x∈G,x≤18
  h5 : s.p5.hi = exitCarry F.reverse 0
  h6 : s.p6.hi = exitCarry G.reverse 1
  w5 : emit true 5 s.p5 0 F = G
  w6 : emit false 0 s.p6 1 G = H++[5]

end N152CarrySeparation.TerminalPrefixProduct
