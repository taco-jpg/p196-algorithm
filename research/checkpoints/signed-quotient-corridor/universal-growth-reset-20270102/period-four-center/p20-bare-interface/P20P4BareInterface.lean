import Lean

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Fusion196.P20P4BareInterface

structure Body where
  q : List Nat
  r : List Nat
  li : List Nat
  hi : List Nat
  lfi : List Nat
  hfi : List Nat

def outer : Nat → Body
  | 0 => ⟨[13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7],[11,12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17],[0,1,1,0,0,1,1,1,1,0,1,0,0,0,0,0,1,1,1,1],[1,0,0,1,1,1,1,0,1,0,0,0,0,0,1,1,1,0,0,1],[1,1,1,1,0,0,1,1,0,0,1,1,0,0,0,1,0,0,0,0],[1,1,0,0,1,1,0,0,1,1,0,0,0,1,0,0,0,0,1,1]⟩
  | 1 => ⟨[4,6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15],[10,10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8],[1,0,0,0,0,1,0,0,1,1,0,0,0,0,1,0,1,1,1,1],[0,0,1,1,0,0,1,1,0,0,0,0,1,0,1,1,1,1,1,0],[0,1,1,1,1,0,0,0,0,1,1,0,0,1,1,0,0,1,1,1],[1,1,1,0,0,0,0,1,1,0,0,1,1,0,0,1,1,1,0,1]⟩
  | 2 => ⟨[1,2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18],[10,3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12],[1,0,0,0,0,0,1,1,1,1,0,1,1,0,0,1,1,1,1,0],[0,0,0,0,1,1,1,0,0,1,1,0,0,1,1,1,1,0,1,0],[1,1,0,0,0,1,0,0,0,0,1,1,1,1,0,0,1,1,0,0],[0,0,0,1,0,0,0,0,1,1,1,1,0,0,1,1,0,0,1,1]⟩
  | _ => ⟨[1,7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5],[6,8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13],[0,0,0,0,1,0,1,1,1,1,1,0,0,0,0,1,0,0,1,1],[0,0,1,0,1,1,1,1,1,0,0,0,1,1,0,0,1,1,0,0],[1,0,0,1,1,0,0,1,1,1,0,1,1,1,1,0,0,0,0,1],[0,1,1,0,0,1,1,1,0,1,1,1,1,0,0,0,0,1,1,0]⟩
def inner : Nat → Body
  | 0 => ⟨[0,9,18,9],[10,10,8,8],[1,0,0,1],[1,1,0,0],[0,1,1,0],[1,0,0,1]⟩
  | 1 => ⟨[1,1,17,17],[9,2,9,16],[1,0,0,1],[0,1,1,0],[1,1,0,0],[0,1,1,0]⟩
  | 2 => ⟨[9,6,9,12],[2,16,16,2],[1,1,0,0],[0,1,1,0],[0,0,1,1],[1,1,0,0]⟩
  | _ => ⟨[5,13,13,5],[10,9,8,9],[0,0,1,1],[1,1,0,0],[0,1,1,0],[0,0,1,1]⟩

def digitAt (w : List Nat) (i : Int) : Nat :=
  w[(i % Int.ofNat w.length).toNat]?.getD 0

def emit : Nat → List Nat → List Nat
  | _, [] => []
  | c, q::qs => (q+c)%10 :: emit ((q+c)/10) qs

/-- Exact original columns of a mixed seam. The interval -9..8
holds both true periodic carry inlets; growth shifts the high
digit by one before folding, so r is on -8..8. -/
def seamNext (t phi a b : Nat) : List Nat :=
  let P := outer t
  let Q := inner ((t+phi)%4)
  let ai : Int := Int.ofNat a
  let bi : Int := Int.ofNat b
  let q := (List.range 18).map fun j =>
    let i : Int := Int.ofNat j-9
    if i<0 then digitAt P.q (ai+i) else digitAt Q.q (bi+i)
  let lo := emit (digitAt P.li (ai-9)) q
  let hi := (emit (digitAt Q.hi (bi+8)) q.reverse).reverse
  let r := List.zipWith (·+·) lo.tail (hi.take 17)
  let lf := emit (digitAt P.lfi (ai-8)) r
  let hf := (emit (digitAt Q.hfi (bi+8)) r.reverse).reverse
  List.zipWith (·+·) lf hf

/-- Every next seam offset is forced into the intersection of the
two mismatch bounds. No independent shift parameter search. -/
def limits (t phi a b : Nat) : Int × Int :=
  let P := outer ((t+1)%4)
  let Q := inner ((t+phi+1)%4)
  let q := seamNext t phi a b
  ((List.range 17).zip q).foldl (fun (lo,hi) (j,v) =>
    let i : Int := Int.ofNat j-8
    let l := if v==digitAt Q.q (Int.ofNat b+i) then lo else max lo (i+1)
    let h := if v==digitAt P.q (Int.ofNat a+i) then hi else min hi i
    (l,h)) (-8,9)

def moves (t phi a b : Nat) : List Int :=
  let (lo,hi) := limits t phi a b
  ((List.range 11).map fun j => Int.ofNat j-5).filter fun d =>
    decide (lo≤d ∧ d≤hi)

def sh (a : Nat) (d : Int) (m : Nat) : Nat :=
  ((Int.ofNat a+d) % Int.ofNat m).toNat

/-- A finite layer of offsets. The bounds guard checks that every
possible move is covered by moves; then every accepted move has
an empty next mismatch interval. -/
def layerOK (t phi : Nat) : Bool :=
  (List.range 20).all fun a => (List.range 4).all fun b =>
    let (lo,hi) := limits t phi a b
    decide (-5≤lo ∧ hi≤5) &&
    (moves t phi a b).all fun d =>
      (moves ((t+1)%4) phi (sh a d 20) (sh b d 4)).isEmpty

theorem layer00 : layerOK 0 0 = true := by decide
theorem layer01 : layerOK 0 1 = true := by decide
theorem layer02 : layerOK 0 2 = true := by decide
theorem layer03 : layerOK 0 3 = true := by decide
theorem layer10 : layerOK 1 0 = true := by decide
theorem layer11 : layerOK 1 1 = true := by decide
theorem layer12 : layerOK 1 2 = true := by decide
theorem layer13 : layerOK 1 3 = true := by decide
theorem layer20 : layerOK 2 0 = true := by decide
theorem layer21 : layerOK 2 1 = true := by decide
theorem layer22 : layerOK 2 2 = true := by decide
theorem layer23 : layerOK 2 3 = true := by decide
theorem layer30 : layerOK 3 0 = true := by decide
theorem layer31 : layerOK 3 1 = true := by decide
theorem layer32 : layerOK 3 2 = true := by decide
theorem layer33 : layerOK 3 3 = true := by decide

theorem all_layers (t phi : Nat) (ht : t<4) (hp : phi<4) :
    layerOK t phi = true := by
  have et : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  have ep : phi=0 ∨ phi=1 ∨ phi=2 ∨ phi=3 := by omega
  rcases et with e | e | e | e <;> subst t <;>
    rcases ep with e | e | e | e <;> subst phi <;>
    first | exact layer00 | exact layer01 | exact layer02 | exact layer03
    | exact layer10 | exact layer11 | exact layer12 | exact layer13
    | exact layer20 | exact layer21 | exact layer22 | exact layer23
    | exact layer30 | exact layer31 | exact layer32 | exact layer33

theorem no_two_moves (t phi a b : Nat) (d : Int)
    (ht : t<4) (hp : phi<4) (ha : a<20) (hb : b<4)
    (hd : d ∈ moves t phi a b) :
    moves ((t+1)%4) phi (sh a d 20) (sh b d 4) = [] := by
  have h := all_layers t phi ht hp
  unfold layerOK at h
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  have h3 := (Bool.and_eq_true.mp h2).2
  exact List.isEmpty_iff.mp (List.all_eq_true.mp h3 d hd)

end Fusion196.P20P4BareInterface

#print axioms Fusion196.P20P4BareInterface.all_layers
#print axioms Fusion196.P20P4BareInterface.no_two_moves
