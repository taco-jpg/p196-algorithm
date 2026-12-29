import UniformCycleSearch
namespace Native790.TwoHeadDiagnostic
open Fusion196.LiteralNormalizedLeft Fusion196.LiteralDeterministicLimit
open Native790.UniformCycleSearch
set_option autoImplicit false
set_option Elab.async false

abbrev LState := List Nat×Nat

def starts : List LState :=
  (List.range 18).flatMap (fun a=>
    (List.range 19).flatMap (fun b=>
      ([6,12].filter (fun x=>decide (b≠x))).map (fun x=>([a+1,b],x))))

inductive Stop where
  | width (d : Nat) (q : LState)
  | returned (d : Nat) (q : LState)
  | horizon (d : Nat) (q : LState)
  deriving Repr, DecidableEq

/-- Bounded exact traversal, stops at first out-of-width state or
first repeated full literal left state (phase included). -/
def probe (W : Nat) : Nat→Nat→LState→List LState→Stop
  | 0,d,q,_ => .horizon d q
  | n+1,d,q,seen =>
    let r := normLeftUpdate q
    if W<r.1.length then .width (d+1) r
    else if r∈seen then .returned (d+1) r
    else probe W n (d+1) r (r::seen)

def run (W D : Nat) (q : LState) : Stop := probe W D 0 q [q]

def isWidth : Stop→Bool
  | .width _ _ => true
  | _ => false

def isRepeat : Stop→Bool
  | .returned _ _ => true
  | _ => false

def isHorizon : Stop→Bool
  | .horizon _ _ => true
  | _ => false

def records (W D : Nat) : List (LState×Stop) := starts.map (fun q=>(q,run W D q))

def summary (W D : Nat) : Nat×Nat×Nat :=
  let xs := records W D
  ((xs.filter (fun z=>isWidth z.2)).length,
    (xs.filter (fun z=>isRepeat z.2)).length,
    (xs.filter (fun z=>isHorizon z.2)).length)

#eval let xs:=records 50 100
  (((xs.filter (fun z=>isWidth z.2)).length,(xs.filter (fun z=>isRepeat z.2)).length,(xs.filter (fun z=>isHorizon z.2)).length),
    ((xs.filter (fun z=>isHorizon z.2)).map (fun z=>(z.1, match z.2 with | .horizon d q=>(d,q.1.length) | _=>(0,0)))))
end Native790.TwoHeadDiagnostic
