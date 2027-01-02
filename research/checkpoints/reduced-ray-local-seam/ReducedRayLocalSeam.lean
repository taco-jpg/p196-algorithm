import Std
namespace ReducedRayLocalSeam
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev Pair := Nat × Nat
abbrev Bit := Fin 2
def matched (x : Nat) : Pair := (x,x)
def decPair (i : Nat) : Pair :=
  if i<10 then matched i else if i=10 then (0,9) else (9,0)
def encPair (p : Pair) : Option Nat :=
  if p.1=p.2 ∧ p.1≤9 then some p.1
  else if p=(0,9) then some 10
  else if p=(9,0) then some 11 else none

structure CellOut where
  next : Pair
  highAff : Nat
  lowAff : Nat
  highAdd : Nat
  lowAdd : Nat
  q : Nat
deriving DecidableEq

/-- Ordinary affine column, followed by exact original reduced digit pair.
Pairs are (high,low); e,h are the two deeper incoming high carry bits.
c,a are the incoming low affine/reversal-add bits. -/
def cell (prev here : Pair) (c a e h : Nat) : CellOut :=
  let low := prev.2+here.2+c
  let high := prev.1+here.1+e
  let q := low%10+high%10
  let l := (q+a)/10
  let r := (q+h)/10
  ⟨(q-9*l,q-9*r),high/10,low/10,r,l,q⟩

def y (t : Nat) : Nat := [1,4,9,7].getD t 0
def c (t : Nat) : Nat := [0,0,1,1].getD t 0
def a (t : Nat) : Nat := [0,1,0,0].getD t 0
def third (t : Nat) (p : Pair) (e h : Nat) : CellOut :=
  cell (matched (y t)) p (c t) (a t) e h

/-- Entire third-column necessary relation, with both opposite pairs and
all four phases. Bit labels remain distinct. No cap-depth search. -/
def edge (s e h : Nat) : Option Nat :=
  let t := s/12
  let o := third t (decPair (s%12)) e h
  if o.highAff=c t then
    (encPair o.next).map (fun k => ((t+1)%4)*12+k)
  else none
def edges (s : Nat) : List Nat :=
  (List.range 4).filterMap (fun b => edge s (b/2) (b%2))
def states : List Nat := List.range 48
def prune (xs : List Nat) : List Nat :=
  xs.filter (fun s => (edges s).any (fun t => xs.contains t))
def p1 := prune states
def p2 := prune p1
def p3 := prune p2

theorem third_relation_counts :
    states.length=48 ∧
    ((states.map (fun s => (edges s).length)).foldl (·+·) 0)=142 ∧
    p1.length=38 ∧ p2.length=33 ∧ p3.length=31 ∧ prune p3=p3 := by decide

def oldThird (t : Nat) : Nat := [0,3,6,2].getD t 0
def oldE (t : Nat) : Nat := [1,1,0,1].getD t 0

theorem old_third_wave : ∀ (t : Fin 4) (h : Bit),
    let o := third t.val (matched (oldThird t.val)) (oldE t.val) h.val
    o.next=matched (oldThird ((t.val+1)%4)) ∧
    o.highAff=c t.val := by decide

/-- Phase A forces high fourth9 and either low9 or low0; both choices
contradict required high affine carry by phase C. -/
def oldFourthCompatible (p : Pair) (e0 h0 e1 h1 e2 : Nat) : Bool :=
  let o0 := cell (matched 0) p 0 0 e0 h0
  let o1 := cell (matched 3) o0.next 0 1 e1 h1
  let o2 := cell (matched 6) o1.next 1 1 e2 0
  o0.highAff==1 && o1.highAff==1 && o2.highAff==0

theorem old_fourth_obstruction : ∀ (p : Fin 12) (e0 h0 e1 h1 e2 : Bit),
    oldFourthCompatible (decPair p.val) e0.val h0.val e1.val h1.val e2.val=false := by decide

/-- A distinct compatible local four-column temporal waveform. It has
no actual deeper closure assumption or assertion. -/
def thirdW (t : Nat) : Nat := [1,4,8,7].getD t 0
def fourthW (t : Nat) : Nat := [2,7,3,3].getD t 0
def deepE (t : Nat) : Nat := [1,1,0,1].getD t 0
def fourthE (t : Nat) : Nat := [0,1,1,1].getD t 0
def fourthC (t : Nat) : Nat := [0,0,1,1].getD t 0
def fourthA (t : Nat) : Nat := [0,1,1,1].getD t 0

theorem supported_third : ∀ t : Fin 4,
    let o := third t.val (matched (thirdW t.val)) (fourthE t.val) 0
    o.next=matched (thirdW ((t.val+1)%4)) ∧ o.highAff=c t.val ∧
    o.lowAff=fourthC t.val ∧ o.lowAdd=fourthA t.val ∧
    o.q=[4,17,16,10].getD t.val 0 := by decide

theorem supported_fourth : ∀ (t : Fin 4) (h : Bit),
    let o := cell (matched (thirdW t.val)) (matched (fourthW t.val))
      (fourthC t.val) (fourthA t.val) (deepE t.val) h.val
    o.next=matched (fourthW ((t.val+1)%4)) ∧ o.highAff=fourthE t.val ∧
    o.lowAff=[0,1,1,1].getD t.val 0 ∧ o.highAdd=0 ∧ o.lowAdd=0 ∧
    o.q=[7,3,3,2].getD t.val 0 := by decide

/-- Required interface at phase A if a scalar2 stock begins immediately at
the fourth column and must emit scalar8 throughout. The next B third must
still have high affine outgoing zero. -/
def directScalarAtFourth (p : Pair) (h4 eB : Nat) : Bool :=
  let c4 := (1+p.2)/10
  let prep := cell p (matched 2) c4 0 0 h4
  let o3 := third 0 p prep.highAff prep.highAdd
  let o4 := cell p (matched 2) c4 o3.lowAdd 0 h4
  o3.highAff==0 && o4.lowAff==0 && o4.next==matched 8 &&
    (4+o3.next.1+eB)/10==0

theorem direct_scalar_fourth_no_go : ∀ (p : Fin 12) (h4 eB : Bit),
    directScalarAtFourth (decPair p.val) h4.val eB.val=false := by decide

/-- For the supported fourth waveform even a single phase-A scalar fifth
stock of digit 2,5,8 cannot match. The deep affine bit is its forced
homogeneous stock carry. -/
def directScalarAtFifth (r nextR : Nat) (h : Nat) : Bool :=
  let k := if 5≤r then 1 else 0
  let o := cell (matched 2) (matched r) 0 0 k h
  o.highAff==1 && o.next==matched nextR

theorem direct_scalar_fifth_no_go : ∀ h : Bit,
    directScalarAtFifth 2 8 h.val=false ∧
    directScalarAtFifth 5 2 h.val=false ∧
    directScalarAtFifth 8 5 h.val=false := by decide

#print axioms third_relation_counts
#print axioms old_third_wave
#print axioms old_fourth_obstruction
#print axioms supported_third
#print axioms supported_fourth
#print axioms direct_scalar_fourth_no_go
#print axioms direct_scalar_fifth_no_go
end ReducedRayLocalSeam
