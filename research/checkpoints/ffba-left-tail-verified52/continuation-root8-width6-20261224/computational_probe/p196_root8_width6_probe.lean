import P196.UniformCapLeftTailDynamics.OddOpeningFamily

namespace RootEightWidthSixProbe
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

def frame (t : Nat) := leftFrame (tableFrame (t%76))
  (uniformCarry t 0) (uniformDigit t 0) (uniformValue (t+1) 0)

def next (t : Nat) (Q : List Nat) : List Nat :=
  let raw := frameWindow (frame t) (Q++[uniformValue t 0,uniformValue t 0])
  (raw.drop (frame t).targetLeft.length).take Q.length

def trace (t : Nat) : Nat → List Nat → List (Nat × List Nat × Bool × List Nat)
  | 0,_ => []
  | n+1,Q =>
    let Z := next t Q
    let ok := acceptB (frame t) (Q++[uniformValue t 0,uniformValue t 0])
      (Z++[uniformValue (t+1) 0,uniformValue (t+1) 0])
    (t,Q,ok,Z) :: (if ok then trace (t+1) n Z else [])

#eval trace 0 20 [17,1,0,8,6,2]
#eval trace 0 20 [18,2,0,8,6,2]
end RootEightWidthSixProbe
