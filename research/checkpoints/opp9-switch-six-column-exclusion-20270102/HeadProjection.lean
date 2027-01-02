import Std
/-! Targeted finite head projection certificate. Draft, not kernel verified.
The paper adapter explains why every physical orbit projects to this relation. -/
namespace Opp9SwitchProjection
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Frontier := List Nat × List Nat × List Nat
def bits : List Nat := [0,1]
def W : List Bool := [true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,false,true,false]
def P : List Nat := [15,6,12,3,7,14,5,10,1,3,7,15]
def Q : List Nat := [15,6,12,3,7,14,5,10,1,3,7,14,5,11,2,5,11,2]
def headNext (g : Bool) (q b : Nat) : Nat :=
  if g then q % 10 + 1 else 2*q+b
def headPaths (w : List Bool) : List (List Nat) :=
  w.foldl (fun ps g => ps.flatMap fun p =>
    let q := p.getLast!
    (bits.filter fun b => (decide (q+b >= 10) == g)).map fun b =>
      p ++ [headNext g q b]) ((List.range 18).map fun i => [i+1])
def headFront : List Bool → List Nat → List Frontier
  | [], [_] => [([],[],[])]
  | g::gs, q::n::qs =>
    (bits.filter fun r => (decide (q+r >= 10) == g) && headNext g q r == n).flatMap fun r =>
      (headFront gs (n::qs)).map fun (ls,rs,bs) => (q/10::ls,r::rs,(q+r)%10::bs)
  | _, _ => []
def walk : List Bool → List Nat → List Nat → List Nat → Nat → List Frontier
  | [], [], [], [], _ => [([],[],[])]
  | g::gs, l::ls, h::hs, p::ps, q =>
    (bits.filter fun r => (q+r)/10 == h).flatMap fun r =>
      let a := (q+l)%10
      let b := (q+r)%10
      let n := a + (if g then p else b)
      (walk gs ls hs ps n).map fun (u,v,z) => ((q+l)/10::u,r::v,b::z)
  | _,_,_,_,_ => []
def lift (w : List Bool) (s : List Frontier) : List Frontier :=
  (s.flatMap fun (l,h,p) => (List.range 19).flatMap (walk w l h p)).eraseDups
def project (w : List Bool) (H : List Nat) (k : Nat) : List Frontier :=
  (List.range k).foldl (fun s _ => lift w s) (headFront w H).eraseDups
theorem scalarSplit : (headPaths W).all (fun p => p.take 12 == P || p.take 18 == Q) = true := by decide
theorem excludeP : project (W.take 11) P 5 = [] := by decide
theorem excludeQ : project (W.take 17) Q 1 = [] := by decide
#print axioms scalarSplit
#print axioms excludeP
#print axioms excludeQ
end Opp9SwitchProjection
