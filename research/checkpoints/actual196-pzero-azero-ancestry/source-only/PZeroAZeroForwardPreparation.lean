import P196.Agent104P620Witness.ActualPrefix
/-! SOURCE_ONLY_UNCOMPILED executable counterpart to the new a=0 three-NG
five-column exploration. No #eval command below has been invoked. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroForwardPreparation
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
set_option autoImplicit false
structure Path where
  z : Nat
  r : Nat
  b : Nat
  c : Nat
  fourth : Nat
  fifth : Nat
  words : List (List Nat)
  bits : List Nat
  deriving Repr, Inhabited

def matches : List Path := do
  let b ← List.range 2
  let U ← List.range 19
  let X ← List.range 19
  let x ← List.range 2
  let g := [1,10,17+b,U,X]
  let f := forwardPrefix g x
  if f.take 3 != [3,1,16+2*b] then [] else do
    let y ← List.range 2
    let e := forwardPrefix f y
    let z ← List.range 2
    if e.take 3 != [6,3,12+z+4*b] then [] else do
      let w ← List.range 2
      let d := forwardPrefix e w
      let r ← List.range 2
      let c ← List.range 2
      if e.take 4 == [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] &&
          d.take 4 == [12,7,4+2*z+9*b,2+3*z+2*r+9*c] then
        return { z:=z, r:=r, b:=b, c:=c, fourth:=U, fifth:=X,
          words:=[g,f,e,d], bits:=[x,y,w] }
      else []

#eval matches.length
#eval matches
end P196.Actual196NongrowthAdjacency.PZeroAZeroForwardPreparation
