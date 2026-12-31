import P196.Agent104P620Witness.ActualPrefix
/-! SOURCE_ONLY_UNCOMPILED. New uniform scalar relation for the three SAME
nongrowing maps in the a=0 ancestry. Original forwardPrefix is used directly.
No inverse row generator or replacement arithmetic is introduced. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroFourthScalar
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def terminalFourth (z r b c : Nat) : Nat :=
  ([0,10,11,13,9,10,12,13,14,15,17,18,15,16,17,18] : List Nat).getD (8*z+4*r+2*b+c) 0

def terminalCut (z r b c : Nat) : Nat :=
  ([0,1,1,0,1,1,0,0,1,1,0,0,0,0,1,1] : List Nat).getD (8*z+4*r+2*b+c) 0

def middleCut (z r b c : Nat) : Nat :=
  ([0,0,1,0,0,1,0,1,1,1,1,1,0,0,0,0] : List Nat).getD (8*z+4*r+2*b+c) 0

def firstCut (z r b c : Nat) : Nat :=
  ([0,0,1,0,1,0,1,0,0,1,0,1,0,1,0,1] : List Nat).getD (8*z+4*r+2*b+c) 0

def ThreeStepTest (z r b c U x y w : Nat) : Prop :=
  let f := forwardPrefix [1,10,17+b,U] x
  let e := forwardPrefix f y
  let d := forwardPrefix e w
  f.take 3=[3,1,16+2*b] ∧
    e=[6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] ∧
    d=[12,7,4+2*z+9*b,2+3*z+2*r+9*c]

theorem three_step_fourth_classifier :
    ∀ (z r b c : Fin 2) (U : Fin 19) (x y w : Fin 2),
      ThreeStepTest z.val r.val b.val c.val U.val x.val y.val w.val →
      0<z.val+r.val+b.val+c.val ∧
      U.val=terminalFourth z.val r.val b.val c.val ∧
      x.val=terminalCut z.val r.val b.val c.val ∧
      y.val=middleCut z.val r.val b.val c.val ∧
      w.val=firstCut z.val r.val b.val c.val := by
  unfold ThreeStepTest
  decide

#print axioms three_step_fourth_classifier
end P196.Actual196NongrowthAdjacency.PZeroAZeroFourthScalar
