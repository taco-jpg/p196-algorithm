import P196.SeamPeriod76.LiteralCheckerBridge.AlternatingTransport

namespace N76LiteralBridge.AlternatingCharge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior PaperMod11
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def slopes : List Int :=
  [0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,-2]
def evenOffsets : List Int :=
  [0,2,3,2,0,1,-3,7,7,2,2,2,1,0,6,-8,2,1,2,2,-4,0,5,1,-3,0,-2,1,6,1,-1,0,3,1,-2,0,2,12,4,1,7,2,4,0,1,6,6,2,-2,1,0,0,2,8,8,2,4,0,2,1,-2,1,-2,1,2,1,7,2,6,2,5,1,5,2,4,8]
def oddOffsets : List Int :=
  [8,2,5,2,2,1,5,27,9,2,10,2,3,0,8,12,4,1,4,2,4,0,7,1,5,0,0,1,8,1,1,0,5,1,6,0,4,20,12,1,9,2,6,0,9,26,8,2,6,1,2,0,4,28,10,2,6,0,10,1,0,1,6,1,4,1,9,2,8,2,7,1,13,2,6,16]
def evenResidues : List Int :=
  [0,0,2,3,8,0,1,8,2,7,5,2,6,1,2,6,2,2,5,2,6,7,3,5,0,8,5,9,8,6,2,10,9,3,7,9,7,2,8,4,9,7,5,4,8,1,4,6,3,9,8,0,0,2,4,8,7,4,8,2,5,9,8,9,8,2,5,7,5,6,3,5,0,5,1,4]
def oddResidues : List Int :=
  [4,8,7,5,1,2,5,5,6,9,9,10,0,3,6,8,7,4,9,4,10,4,8,7,4,5,10,0,1,8,6,1,2,5,0,6,1,4,1,1,3,9,9,6,1,9,8,8,7,6,2,2,4,4,9,10,0,6,1,10,10,0,1,6,2,4,9,9,9,8,7,7,4,2,6,6]

def coefficient (t : Nat) : Int := slopes.getD (t%76) 0
def frameOffset (t p : Nat) : Int :=
  (if p%2=0 then evenOffsets else oddOffsets).getD (t%76) 0
def residue (t p : Nat) : Int :=
  (if p%2=0 then evenResidues else oddResidues).getD (t%76) 0

def TableFields (t : Fin 76) : Prop :=
  let f := tableFrame t
  f.lowIn≤1 ∧ f.highIn≤1 ∧ ∀ p l h : Fin 2,
    Geometry f l h ∧
    (lowGuard f l=true → highGuard f h=true →
      slope f h=coefficient t ∧ offset f p l h=frameOffset t p)

instance (t : Fin 76) : Decidable (TableFields t) := by
  unfold TableFields Geometry
  infer_instance


end N76LiteralBridge.AlternatingCharge
