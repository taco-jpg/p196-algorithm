import Lean

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Fusion196.P20P4CenterCollision

/-- Codes 0..9 are matched decimal pairs, 10=(0,9), 11=(9,0),
in reduced-ray LSD/MSD order. -/
def low (p : Nat) : Nat := if p=10 then 0 else if p=11 then 9 else p
def high (p : Nat) : Nat := if p=10 then 9 else if p=11 then 0 else p
def code (x y : Nat) : Nat :=
  if x=y then x else if x=0 ∧ y=9 then 10 else if x=9 ∧ y=0 then 11 else 12

def norm : Nat → List Nat → List Nat × List Nat × Nat
  | c, [] => ([],[],c)
  | c, q::qs =>
    let (ds,bs,e) := norm ((q+c)/10) qs
    ((q+c)%10::ds, (q+c)/10::bs,e)

/-- True terminal of the original reduced-ray GF map. The preceding
ordinary pair is supplied explicitly; l,a are the two actual low
incoming affine/addition bits at the cut. There is no inward ghost
bit: both normalizations run through the physical center. -/
def reduced (pre : Nat) (w : List Nat) (odd : Bool) (c l a : Nat) : List Nat :=
  let pairs := (pre::w).zip w
  let x := pairs.map fun (x,y) => low x + low y
  let y := pairs.map fun (x,y) => high x + high y
  let z := w.getLast?.getD 0
  let mid := if odd then [low z+c,high z+c] else [low z+high z]
  let (j,_,_) := norm l (x++mid++y.reverse)
  let q := List.zipWith (·+·) j j.reverse
  let (_,b,_) := norm a q
  List.zipWith (fun d k => d-9*k) q b.reverse

def codes (d : List Nat) : List Nat :=
  (List.zipWith code d d.reverse).take (d.length/2)
def center (d : List Nat) : Nat :=
  if d.length%2=1 then d[d.length/2]?.getD 99 else 99

/-- Local inverse is checked only for the exact two E-to-H terminals.
The preceding pair and both physical low ports are unrestricted. -/
def inverseCase (phase pre x y l a : Nat) : Bool :=
  let d := reduced pre [x,y] false 0 l a
  if phase=0 then
    if d == [3,9,6,0,3] then pre==8 && x==8 && y==1 && l==0 else true
  else
    if d == [6,0,3,9,6] then pre==1 && x==1 && y==8 && l==1 else true

def inverseLayer (phase pre : Nat) : Bool :=
  (List.range 12).all fun x => (List.range 12).all fun y =>
    (List.range 2).all fun l => (List.range 2).all fun a =>
      inverseCase phase pre x y l a

theorem inv0_0 : inverseLayer 0 0 = true := by decide +kernel
theorem inv0_1 : inverseLayer 0 1 = true := by decide +kernel
theorem inv0_2 : inverseLayer 0 2 = true := by decide +kernel
theorem inv0_3 : inverseLayer 0 3 = true := by decide +kernel
theorem inv0_4 : inverseLayer 0 4 = true := by decide +kernel
theorem inv0_5 : inverseLayer 0 5 = true := by decide +kernel
theorem inv0_6 : inverseLayer 0 6 = true := by decide +kernel
theorem inv0_7 : inverseLayer 0 7 = true := by decide +kernel
theorem inv0_8 : inverseLayer 0 8 = true := by decide +kernel
theorem inv0_9 : inverseLayer 0 9 = true := by decide +kernel
theorem inv0_10 : inverseLayer 0 10 = true := by decide +kernel
theorem inv0_11 : inverseLayer 0 11 = true := by decide +kernel
theorem inv1_0 : inverseLayer 1 0 = true := by decide +kernel
theorem inv1_1 : inverseLayer 1 1 = true := by decide +kernel
theorem inv1_2 : inverseLayer 1 2 = true := by decide +kernel
theorem inv1_3 : inverseLayer 1 3 = true := by decide +kernel
theorem inv1_4 : inverseLayer 1 4 = true := by decide +kernel
theorem inv1_5 : inverseLayer 1 5 = true := by decide +kernel
theorem inv1_6 : inverseLayer 1 6 = true := by decide +kernel
theorem inv1_7 : inverseLayer 1 7 = true := by decide +kernel
theorem inv1_8 : inverseLayer 1 8 = true := by decide +kernel
theorem inv1_9 : inverseLayer 1 9 = true := by decide +kernel
theorem inv1_10 : inverseLayer 1 10 = true := by decide +kernel
theorem inv1_11 : inverseLayer 1 11 = true := by decide +kernel

theorem inverse_rigid (p pre : Nat) (hp : p<2) (hpre : pre<12) :
    inverseLayer p pre = true := by
  have ep : p=0 ∨ p=1 := by omega
  have er : pre=0 ∨ pre=1 ∨ pre=2 ∨ pre=3 ∨ pre=4 ∨ pre=5 ∨ pre=6 ∨ pre=7 ∨ pre=8 ∨ pre=9 ∨ pre=10 ∨ pre=11 := by omega
  rcases ep with rfl | rfl <;>
    rcases er with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inv0_0
  · exact inv0_1
  · exact inv0_2
  · exact inv0_3
  · exact inv0_4
  · exact inv0_5
  · exact inv0_6
  · exact inv0_7
  · exact inv0_8
  · exact inv0_9
  · exact inv0_10
  · exact inv0_11
  · exact inv1_0
  · exact inv1_1
  · exact inv1_2
  · exact inv1_3
  · exact inv1_4
  · exact inv1_5
  · exact inv1_6
  · exact inv1_7
  · exact inv1_8
  · exact inv1_9
  · exact inv1_10
  · exact inv1_11

/-- A full quantifier version of the local conditional. -/
theorem terminal_inverse (p pre x y l a : Nat) (hp : p<2) (hr : pre<12)
    (hx : x<12) (hy : y<12) (hl : l<2) (ha : a<2) :
    inverseCase p pre x y l a = true := by
  have h := inverse_rigid p pre hp hr
  unfold inverseLayer at h
  exact List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp h x (List.mem_range.mpr hx))
        y (List.mem_range.mpr hy))
      l (List.mem_range.mpr hl))
    a (List.mem_range.mpr ha)


structure CenterState where
  w : List Nat
  odd : Bool
  c : Nat
  pre : Nat
  l : Nat
  a : Nat
  phase : Nat
  k : Nat
  stock : Nat

def stateAt : Nat → Nat → CenterState
  | 0,0 => ⟨[7,3,5,3,6,11,7,4,8,3,1,4,8,2,5,3,9,1,2,0,7,3,5,3],true,7,0,0,0,1,0,0⟩
  | 0,1 => ⟨[6,0,8,7,9,2,6,4,6,3,10,2,5,1,6,8,5,1,7,4,6,0,8,8,1],false,99,4,1,0,2,1,3⟩
  | 0,2 => ⟨[1,4,8,2,5,3,9,1,2,0,7,3,5,3,6,11,7,4,8,3,1,4,8,3,11],true,6,3,1,0,3,1,2⟩
  | 0,3 => ⟨[10,2,5,1,6,8,5,1,7,4,6,0,8,7,9,2,6,4,6,3,10,2,5,3,6,4],false,99,3,1,0,0,2,1⟩
  | 0,4 => ⟨[7,3,5,3,6,11,7,4,8,3,1,4,8,2,5,3,9,1,2,0,7,3,5,8,11,0],true,9,0,0,0,1,2,0⟩
  | 1,0 => ⟨[2,6,4,6,3,10,2,5,1,6,8,5,1,7,4,6,0,8,7,9,2,6,4,6],true,2,9,1,1,1,2,0⟩
  | 1,1 => ⟨[3,9,1,2,0,7,3,5,3,6,11,7,4,8,3,1,4,8,2,5,3,9,1,1,8],false,99,5,0,1,2,3,3⟩
  | 1,2 => ⟨[8,5,1,7,4,6,0,8,7,9,2,6,4,6,3,10,2,5,1,6,8,5,1,6,10],true,3,6,0,1,3,3,2⟩
  | 1,3 => ⟨[11,7,4,8,3,1,4,8,2,5,3,9,1,2,0,7,3,5,3,6,11,7,4,6,3,5],false,99,6,0,1,0,0,1⟩
  | 1,4 => ⟨[2,6,4,6,3,10,2,5,1,6,8,5,1,7,4,6,0,8,7,9,2,6,4,1,10,9],true,0,9,1,1,1,0,0⟩
  | _,_ => ⟨[],false,99,0,0,0,0,0,0⟩
def p4 : Nat → List Nat
  | 0 => [5,4,4,5]
  | 1 => [0,10,9,11]
  | 2 => [1,1,8,8]
  | _ => [11,6,10,3]

def terminalStock (s : CenterState) : Nat :=
  let ref := (List.range s.w.length).map fun j =>
    (p4 s.phase)[(s.k+3*s.w.length+j)%4]?.getD 99
  ((List.zipWith (·==·) s.w ref).reverse.takeWhile id).length

def collisionEdge (side age : Nat) : Bool :=
  let s := stateAt side age
  let t := stateAt side (age+1)
  let d := reduced s.pre s.w s.odd s.c s.l s.a
  codes d == t.w && center d == t.c &&
  d.length == 2*t.w.length + (if t.odd then 1 else 0) &&
  terminalStock s == s.stock && terminalStock t == t.stock

theorem collision0 :
    collisionEdge 0 0 = true ∧ collisionEdge 0 1 = true ∧
    collisionEdge 0 2 = true ∧ collisionEdge 0 3 = true := by decide +kernel

theorem collision1 :
    collisionEdge 1 0 = true ∧ collisionEdge 1 1 = true ∧
    collisionEdge 1 2 = true ∧ collisionEdge 1 3 = true := by decide +kernel

def failedReemit (side l a : Nat) : Bool :=
  let d := if side=0 then reduced 8 [11,0] true 9 l a
    else reduced 1 [10,9] true 0 l a
  (codes d).getLast?.getD 99 == (if side=0 then 0 else 9)

theorem no_immediate_reemit :
    (List.range 2).all (fun side => (List.range 2).all fun l =>
      (List.range 2).all fun a => failedReemit side l a) = true := by decide

end Fusion196.P20P4CenterCollision

#print axioms Fusion196.P20P4CenterCollision.terminal_inverse
#print axioms Fusion196.P20P4CenterCollision.collision0
#print axioms Fusion196.P20P4CenterCollision.collision1
#print axioms Fusion196.P20P4CenterCollision.no_immediate_reemit
