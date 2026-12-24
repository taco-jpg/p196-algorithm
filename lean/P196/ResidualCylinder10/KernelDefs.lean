import P196.ResidualCylinder10.Data
import Std

/-! Standalone finite calculation over the exact frozen57-root data.
The complete phase frames, both recursive decimal normalizations, all source
bounds, both actual carry-selected guards, and the entire window are checked.
A separate canonical bridge identifies these copied definitions with Prefix. -/
namespace P196ResidualCylinder10.FiniteKernel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure Frame where
  lowIn : Nat
  highIn : Nat
  move : Nat
  lowHead0 : List Nat
  highLeft0 : List Nat
  highRight0 : List Nat
  prefix0 : Bool
  suffix0 : Bool
  lowHead1 : List Nat
  highLeft1 : List Nat
  highRight1 : List Nat
  prefix1 : Bool
  suffix1 : Bool
  targetLeft : List Nat
  targetRight : List Nat

def digits : List Nat → Nat → List Nat
  | [], _ => []
  | a::A,c => (a+c)%10 :: digits A ((a+c)/10)

def exitCarry : List Nat → Nat → Nat
  | [], c => c
  | a::A,c => exitCarry A ((a+c)/10)

def window (Q : List Nat) (li hi : Nat) (L H R : List Nat) : List Nat :=
  List.zipWith (·+·) (digits Q li ++ L) (H ++ ((digits Q.reverse hi).reverse ++ R))

def frameWindow (f : Frame) (Q : List Nat) : List Nat :=
  let lo := exitCarry Q f.lowIn
  let hi := exitCarry Q.reverse f.highIn
  window Q f.lowIn f.highIn
    (if lo=0 then f.lowHead0 else f.lowHead1)
    (if hi=0 then f.highLeft0 else f.highLeft1)
    (if lo=0 then f.highRight0 else f.highRight1)

def acceptB (f : Frame) (Q Z : List Nat) : Bool :=
  Q.all (fun x => decide (x≤18)) &&
  (if exitCarry Q.reverse f.highIn=0 then f.prefix0 else f.prefix1) &&
  decide (frameWindow f Q=f.targetLeft++Z++f.targetRight) &&
  (if exitCarry Q f.lowIn=0 then f.suffix0 else f.suffix1)

def sixValue (t : Nat) : Nat := [2,4,8,16,14,10].getD (t%6) 0

def phaseFrame : Nat → Frame
  | 0 => ⟨0,1,0,[0],[2],[],true,true,[1],[2],[],true,true,[],[5]⟩
  | 1 => ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩
  | 2 => ⟨0,1,0,[0],[8],[],true,true,[1],[8],[],true,true,[],[2]⟩
  | 3 => ⟨1,0,0,[2],[],[2],true,true,[3],[],[2],true,true,[],[4]⟩
  | 4 => ⟨1,0,0,[4],[5],[],true,true,[5],[5],[],true,true,[],[5]⟩
  | 5 => ⟨1,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩
  | 6 => ⟨0,1,0,[0],[2],[],true,true,[1],[2],[],true,true,[],[5]⟩
  | 7 => ⟨0,0,1,[5],[],[5],true,true,[6],[],[5],true,true,[8],[]⟩
  | 8 => ⟨0,0,0,[4],[8],[],true,true,[5],[8],[],true,true,[],[5]⟩
  | 9 => ⟨1,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩
  | 10 => ⟨1,1,0,[0],[5],[],true,true,[1],[5],[],true,true,[],[5]⟩
  | 11 => ⟨1,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩
  | 12 => ⟨0,1,0,[0],[2],[],true,true,[1],[2],[],true,true,[],[2]⟩
  | 13 => ⟨0,0,0,[2],[],[2],true,true,[3],[],[2],true,true,[],[4]⟩
  | 14 => ⟨0,0,0,[4],[8],[],true,true,[5],[8],[],true,true,[],[5]⟩
  | _ => ⟨0,1,0,[0],[2],[],true,true,[1],[2],[],true,true,[],[5]⟩

def extractNext (width t : Nat) (Q : List Nat) : List Nat :=
  let f := phaseFrame t
  let u := sixValue t
  ((frameWindow f ([u,u]++Q)).drop (f.targetLeft.length+2)).take width

def capStepB (t : Nat) (Q Z : List Nat) : Bool :=
  let u := sixValue t
  let v := sixValue ((t+1)%228)
  acceptB (phaseFrame t) ([u,u]++Q) ([v,v]++Z)

def traceRow (a b t : Nat) : List Nat :=
  (prefixes.getD (3*a+b) []).getD t []

def failedAt (a b : Nat) : Nat := failurePhases.getD (3*a+b) 0

/-- Exactly the recorded initial row, every forced successor, and one complete
failed check.  Earlier accepted edges need not be taken on trust. -/
def Certificate (a b : Nat) : Prop :=
  failedAt a b < 15 ∧
  traceRow a b 0 = root a (16+b) ∧
  (∀ j : Fin (failedAt a b),
    extractNext 13 j.val (traceRow a b j.val) = traceRow a b (j.val+1)) ∧
  capStepB (failedAt a b) (traceRow a b (failedAt a b))
    (extractNext 13 (failedAt a b) (traceRow a b (failedAt a b))) = false

end P196ResidualCylinder10.FiniteKernel
