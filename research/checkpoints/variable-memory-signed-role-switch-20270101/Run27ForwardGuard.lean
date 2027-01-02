import Std

/-! Exact Run27 base/pump arithmetic and rank-jump lower bound.
The physical insertion and homogeneous-core adapter are proved in
run27-forward-guard.md. No recurrence is claimed. -/
namespace Run27ForwardGuard
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def emit : List Nat → Nat → List Nat × Nat
  | [], c => ([],c)
  | q::qs,c =>
    let (d,k) := emit qs ((q+c)/10)
    ((q+c)%10::d,k)

def full (q : List Nat) (c : Option Nat) : List Nat :=
  q ++ c.toList ++ q.reverse

def stepRaw (q : List Nat) (c : Option Nat) :
    List Nat × Option Nat × Nat :=
  let (d,g) := emit (full q c) 0
  let v := if g=1 then d++[1] else d
  let w := v.length/2
  let p := List.zipWith (·+·) v v.reverse
  (p.take w, if v.length%2=1 then p[w]? else none, g)

def port (q : List Nat) (c : Option Nat) (i : Nat) :
    Nat × Nat × Nat :=
  let l := (emit (q.take i) 0).2
  let k := (emit q 0).2
  let hEnd := match c with
    | none => k
    | some x => (x+k)/10
  let h := (emit ((q.drop i).reverse) hEnd).2
  let prev := q[i-1]?.getD 0
  (l,h,(prev+h)%10)

def pump (q : List Nat) (l h pending : Nat) (g : Bool) :
    List Nat × Nat × Nat × Nat :=
  let (a,L) := emit q l
  let (b0,H) := emit q.reverse h
  let b := b0.reverse
  let o := List.zipWith (·+·) a (if g then pending::b else b)
  (o,L,H,b.getLast?.getD 0)

def base0 : List Nat := [10,0,4,3,3,3,4,4,4,3,10,9,11,10,10,9,10,10,10,10,7,3,4,3,4,4,4,3,3,4,4,1,10,9,10,10,11,1,10,4,4,4,14,4,4,14,10,5,14,13,13,13,14,5,7,14,12,14,14,14,13,13,14,13,17]
def center0 : Option Nat := none
def base1 : List Nat := [1,1,4,7,6,6,7,8,8,7,4,1,2,3,2,1,1,2,2,2,8,10,7,7,7,8,8,7,6,7,8,5,2,1,1,2,3,3,2,5,8,8,9,9,8,9,6,6,10,9,8,8,9,10,12,12,8,8,10,10,9,8,9,9,12]
def center1 : Option Nat := some 16
def base2 : List Nat := [2,2,8,14,12,12,14,16,16,14,8,2,4,6,4,2,2,4,4,4,17,0,15,14,14,16,16,14,12,14,16,10,4,2,2,4,6,6,4,10,16,16,18,18,16,18,12,13,0,9,17,17,9,1,6,5,17,17,1,1,9,18,9,9,5]
def center2 : Option Nat := some 14
def base3 : List Nat := [4,4,17,9,6,6,10,14,14,9,17,4,8,12,8,4,4,8,8,9,14,2,11,10,10,14,14,10,6,10,14,1,9,4,4,8,12,12,9,1,14,14,18,18,14,18,6,7,2,9,15,15,9,3,12,11,15,15,3,3,9,16,9,9,12]
def center3 : Option Nat := some 8

theorem baseTable :
    stepRaw base0 center0=(base1,center1,1) ∧
    stepRaw base1 center1=(base2,center2,0) ∧
    stepRaw base2 center2=(base3,center3,0) := by decide

theorem basePorts :
    [port base0 center0 7, port base0 center0 34, port base0 center0 52]
      =[(0,0,4),(1,1,0),(1,1,4)] ∧
    [port base1 center1 7, port base1 center1 34, port base1 center1 52]
      =[(0,0,7),(0,0,1),(0,1,9)] ∧
    [port base2 center2 7, port base2 center2 34, port base2 center2 52]
      =[(1,1,5),(0,0,2),(1,0,7)] := by decide

theorem growthPumps :
    pump [4,4,4,4] 0 0 4 true=([8,8,8,8],0,0,4) ∧
    pump [10,0,10,9] 1 1 0 true=([1,1,1,1],1,1,0) ∧
    pump [14,4,14,13] 1 1 4 true=([9,9,9,9],1,1,4) := by decide

theorem firstFlatPumps :
    pump [8,8,8,8] 0 0 7 false=([16,16,16,16],0,0,8) ∧
    pump [1,1,1,1] 0 0 1 false=([2,2,2,2],0,0,1) ∧
    pump [9,9,9,9] 0 1 9 false=([9,9,9,9],0,1,0) := by decide

theorem secondFlatPumps :
    pump [16,16,16,16] 1 1 5 false=([14,14,14,14],1,1,7) ∧
    pump [2,2,2,2] 0 0 2 false=([4,4,4,4],0,0,2) ∧
    pump [9,9,9,9] 1 0 7 false=([9,9,9,9],1,0,9) := by decide

theorem homogeneousResidue (q l h a b : Int)
    (ha : a=q-9*l) (hb : b=q-9*h) :
    (a+b)%9=(2*q)%9 := by omega

theorem targetContainsCore (k d t g i : Int)
    (hd : 1≤d) (hg : g=24*d-1) (ht : g≤t)
    (hi : 52+8*k+t≤i ∧ i≤52+12*k-1-t+g) :
    52+8*(k+d)≤i ∧ i≤52+12*(k+d)-1 := by omega

theorem emptyCoreTime (k d t g : Int)
    (hg : g=24*d-1)
    (h : ¬ (52+8*k+t≤52+12*k-1-t+g)) :
    2*k+12*d≤t := by omega

theorem noFiveFlats (a b c d e : Int)
    (ha : 1≤a) (hb : 2*a≤b) (hc : 2*b≤c)
    (hd : 2*c≤d) (he : 2*d≤e) (hf : e≤9) : False := by omega

theorem rankJump (k d t g : Int)
    (hg : g=24*d-1) (ht : 2*k+12*d≤t)
    (hclock : t≤5*g+4) :
    2*k+1≤108*d := by omega

#print axioms baseTable
#print axioms basePorts
#print axioms growthPumps
#print axioms firstFlatPumps
#print axioms secondFlatPumps
#print axioms homogeneousResidue
#print axioms targetContainsCore
#print axioms emptyCoreTime
#print axioms noFiveFlats
#print axioms rankJump
end Run27ForwardGuard
