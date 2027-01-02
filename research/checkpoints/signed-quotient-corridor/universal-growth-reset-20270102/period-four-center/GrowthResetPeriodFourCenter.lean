import Lean

set_option warningAsError true

namespace Fusion196.GrowthResetPeriodFourCenter

def xs : Nat → List Nat
  | 0 => [5,4,4,5]
  | 1 => [0,0,9,9]
  | 2 => [1,1,8,8]
  | _ => [9,6,0,3]
def ys : Nat → List Nat
  | 0 => [5,4,4,5]
  | 1 => [0,9,9,0]
  | 2 => [1,1,8,8]
  | _ => [0,6,9,3]

def minLow : Nat → List Nat
  | 0 => [0,1,1,0]
  | 1 => [1,1,0,0]
  | 2 => [1,1,0,0]
  | _ => [0,1,1,0]
def minHigh : Nat → List Nat
  | 0 => [0,0,1,1]
  | 1 => [1,1,0,0]
  | 2 => [0,1,1,0]
  | _ => [0,1,1,0]
def moutHigh : Nat → List Nat
  | 0 => [1,0,0,1]
  | 1 => [0,1,1,0]
  | 2 => [0,0,1,1]
  | _ => [0,0,1,1]

def ginLow : Nat → List Nat
  | 0 => [1,0,0,1]
  | 1 => [1,0,0,1]
  | 2 => [1,1,0,0]
  | _ => [0,0,1,1]
def ginHigh : Nat → List Nat
  | 0 => [1,1,0,0]
  | 1 => [0,1,1,0]
  | 2 => [0,1,1,0]
  | _ => [1,1,0,0]
def goutHigh : Nat → List Nat
  | 0 => [0,1,1,0]
  | 1 => [0,0,1,1]
  | 2 => [0,0,1,1]
  | _ => [0,1,1,0]

def rawG : Nat → List Nat
  | 0 => [0,9,18,9]
  | 1 => [1,1,17,17]
  | 2 => [9,6,9,12]
  | _ => [5,13,13,5]

def digitAt (w : List Nat) (i : Nat) : Nat := w[i%4]?.getD 0

def tile (w : List Nat) (s n : Nat) : List Nat :=
  (List.range n).map fun i => digitAt w (s+i)

def sums (w : List Nat) (s n : Nat) : List Nat :=
  (List.range n).map fun i => digitAt w (s+i)+digitAt w (s+i+3)

/-- Exact one-direction decimal normalization. Carries record the
actual outgoing bit of every literal processed column. -/
def norm : Nat → List Nat → List Nat × List Nat × Nat
  | c, [] => ([],[],c)
  | c, q::qs =>
    let d := (q+c)%10
    let b := (q+c)/10
    let (ds,bs,e) := norm b qs
    (d::ds,b::bs,e)

/-- Periodic bulk computation, with both physical directions.
Every adjacent carry closes cyclically. -/
def periodicOK (t : Nat) : Bool :=
  let (a,_,ae) := norm (digitAt (minLow t) 0) (sums (xs t) 0 4)
  let (br,bcr,be) := norm (digitAt (minHigh t) 3) (sums (ys t) 0 4).reverse
  let b := br.reverse
  let q := List.zipWith (·+·) a b
  let (_,lc,le) := norm (digitAt (ginLow t) 0) q
  let (_,hcr,he) := norm (digitAt (ginHigh t) 3) q.reverse
  let hc := hcr.reverse
  let xd := List.zipWith (fun q c => q-9*c) q hc
  let yd := List.zipWith (fun q c => q-9*c) q lc
  ae == digitAt (minLow t) 0 && be == digitAt (minHigh t) 3 &&
  le == digitAt (ginLow t) 0 && he == digitAt (ginHigh t) 3 &&
  bcr.reverse == moutHigh t && hc == goutHigh t &&
  q == rawG t && xd == xs ((t+1)%4) && yd == ys ((t+1)%4)

/-- Eight ordinary pairs immediately before the true center suffice:
both multiplication and reverse-add have a strict reset in every
period, so the outermost retained period has its unique bulk ports.
odd specifies the old D parity, c its actual center when odd.
cp is the intended new reduced center when the old D is even. -/
def centerOK (t s : Nat) (odd : Bool) (c cp : Nat) : Bool :=
  let low := sums (xs t) s 8
  let high := (sums (ys t) s 8).reverse
  let xlast := digitAt (xs t) (s+7)
  let ylast := digitAt (ys t) (s+7)
  let mid := if odd then [xlast+c,ylast+c] else [xlast+ylast]
  let (w,_,me) := norm (digitAt (minLow t) s) (low++mid++high)
  let q := List.zipWith (·+·) w w.reverse
  let (_,cs,ge) := norm (digitAt (ginLow t) s) q
  let reduced := List.zipWith (fun q b => q-9*b) q cs.reverse
  let n := if odd then 9 else 8
  let t' := (t+1)%4
  let target := tile (xs t') s n ++
    (if odd then [] else [cp]) ++ (tile (ys t') s n).reverse
  me == digitAt (moutHigh t) s && ge == digitAt (goutHigh t) s &&
    q.take 4 == tile (rawG t) s 4 &&
    reduced == target

theorem bulk_loop :
    periodicOK 0 = true ∧ periodicOK 1 = true ∧
    periodicOK 2 = true ∧ periodicOK 3 = true := by decide

/-- Center cycle digitAt true old half-width mod4:
B even0 → C odd0 c0 → E even1 → H odd1 c6 →
B even2 → C odd2 c9 → E even3 → H odd3 c3 → B even0.
There are eight actual growth epochs, each followed by one flat
reset clock in the intended strict-GF architecture. -/
theorem true_center_cycle :
    centerOK 0 0 false 0 0 = true ∧
    centerOK 1 0 true 0 0 = true ∧
    centerOK 2 1 false 0 6 = true ∧
    centerOK 3 1 true 6 0 = true ∧
    centerOK 0 2 false 0 9 = true ∧
    centerOK 1 2 true 9 0 = true ∧
    centerOK 2 3 false 0 3 = true ∧
    centerOK 3 3 true 3 0 = true := by decide


/-- The same physical suffix has the full selected raw W tile
all the way to its true center, with no hidden cap or center marker.
wc is the actual W center if old D was even (otherwise ignored). -/
def centerRawOK (t s : Nat) (odd : Bool) (c wc : Nat) : Bool :=
  let low := sums (xs t) s 8
  let high := (sums (ys t) s 8).reverse
  let xlast := digitAt (xs t) (s+7)
  let ylast := digitAt (ys t) (s+7)
  let mid := if odd then [xlast+c,ylast+c] else [xlast+ylast]
  let (w,_,me) := norm (digitAt (minLow t) s) (low++mid++high)
  let n := if odd then 9 else 8
  let target := tile (rawG t) s n
  let q := List.zipWith (·+·) w w.reverse
  me == digitAt (moutHigh t) s &&
    q == target ++ (if odd then [] else [2*wc]) ++ target.reverse

theorem raw_center_cycle :
    centerRawOK 0 0 false 0 0 = true ∧
    centerRawOK 1 0 true 0 0 = true ∧
    centerRawOK 2 1 false 0 3 = true ∧
    centerRawOK 3 1 true 6 0 = true ∧
    centerRawOK 0 2 false 0 9 = true ∧
    centerRawOK 1 2 true 9 0 = true ∧
    centerRawOK 2 3 false 0 6 = true ∧
    centerRawOK 3 3 true 3 0 = true := by decide

end Fusion196.GrowthResetPeriodFourCenter

#print axioms Fusion196.GrowthResetPeriodFourCenter.bulk_loop
#print axioms Fusion196.GrowthResetPeriodFourCenter.true_center_cycle

#print axioms Fusion196.GrowthResetPeriodFourCenter.raw_center_cycle
