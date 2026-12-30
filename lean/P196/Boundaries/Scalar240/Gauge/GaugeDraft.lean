import P196.Boundaries.Scalar240.Core.Spec

/-!
Exact scalar-rotated family and complement-and-cut maps for W20/T240 caps.
GaugePhysical proves both arbitrary-width physical edge transports;
GaugeCycle proves complete 240-row transport and rotation-zero/one existence
equivalence. Existing K1Twist/Agent14ParityFlip supplies the coefficient
glide; PaperCarryCentralizer.norm_complement supplies normalization symmetry.
No actual cap witness, same-width equivalence, or P196 verdict is asserted.
-/
namespace W20ScalarGauge
open W20ScalarT240

def scalarR (r t : Nat) : Nat := scalar (t+r)
def carryR (r t : Nat) : Nat := if 10 ≤ scalarR r t then 1 else 0
def digitR (r t : Nat) : Nat := (scalarR r t+carryR r t)%10

/-- The unchanged physical window with only the right scalar's phase varied. -/
def rawR (r width t : Nat) (src : List Nat) : List Nat :=
  let low := (norm src (leftLow t (cut t))).1
  let high := (norm src.reverse (carryR r t)).1.reverse
  let g := clock t
  let cells := (List.range width).map fun i =>
    low.getD i 0 +
      (if g=0 then high.getD i 0
       else if i=0 then leftHighDigit t (cut t+19)
       else high.getD (i-1) 0)
  let last := digitR r t+
    (if g=0 then digitR r t else high.getD (width-1) 0)
  cells++[last]

/-- All original equations, both actual exits, bounds, and true closing edge. -/
def edgeR (r width t : Nat) (src dst : List Nat) : Bool :=
  let nt := (t+1)%240
  let raw := rawR r width t src
  decide (0<width) &&
  decide (src.length=width) &&
  decide (dst.length=width) &&
  src.all (fun x => decide (x≤18)) &&
  dst.all (fun x => decide (x≤18)) &&
  decide ((norm src (leftLow t (cut t))).2=carryR r t) &&
  decide ((norm src.reverse (carryR r t)).2=leftHigh t (cut t)) &&
  (if advance t=1 then
     decide (raw.getD 0 0=(leftRow nt).getD (cut t%20) 0) &&
     decide (raw.drop 1=dst)
   else
     decide (raw.take width=dst) &&
     decide (raw.getD width 0=scalarR r nt))

def capsR (r width : Nat) (rows : List (List Nat)) : Bool :=
  decide (rows.length=240) &&
  (List.range 240).all fun t =>
    edgeR r width t (rows.getD t []) (rows.getD ((t+1)%240) [])

theorem rawR_zero (width t : Nat) (src : List Nat) :
    rawR 0 width t src=rawWindow width t src := by
  simp [rawR,rawWindow,scalarR,carryR,digitR,scalarCarry,scalarDigit]

theorem edgeR_zero (width t : Nat) (src dst : List Nat) :
    edgeR 0 width t src dst=edgeB width t src dst := by
  simp [edgeR,edgeB,rawR_zero,scalarR,carryR,scalarCarry]

theorem capsR_zero (width : Nat) (rows : List (List Nat)) :
    capsR 0 width rows=capsB width rows := by
  simp [capsR,capsB,edgeR_zero]

/-- Difference between the two cut schedules after the known complement glide. -/
def leftPad (t : Nat) : Bool := decide (t%4=0 ∨ t%4=3)

def complement (J : List Nat) : List Nat := J.map (fun x => 18-x)

/-- The target rotation is explicit. Exactly one coefficient is added:
a prescribed left lattice cell or a prescribed right scalar. -/
def gaugeRow (targetRotation t : Nat) (J : List Nat) : List Nat :=
  if leftPad t then
    (leftRow t).getD (cut t%20) 0 :: complement J
  else complement J++[scalarR targetRotation t]

def gaugeRows (targetRotation shift : Nat) (rows : List (List Nat)) :
    List (List Nat) :=
  (List.range 240).map fun t =>
    gaugeRow targetRotation t (rows.getD ((t+shift)%240) [])

theorem gaugeRow_length (r t : Nat) (J : List Nat) :
    (gaugeRow r t J).length=J.length+1 := by
  unfold gaugeRow
  split <;> simp [complement]

theorem gaugeRows_length (r shift : Nat) (rows : List (List Nat)) :
    (gaugeRows r shift rows).length=240 := by simp [gaugeRows]

/-- Exact physical transport proposition. Every actual source port and output
equation occurs inside edgeR; no free carry witnesses replace normalization. -/
def EdgeTransport (shift rotationDelta : Nat) : Prop :=
  ∀ (r : Fin 6) (width t : Nat) (src dst : List Nat), t<240 →
    edgeR r.val width ((t+shift)%240) src dst=true →
    edgeR ((r.val+rotationDelta)%6) (width+1) t
      (gaugeRow ((r.val+rotationDelta)%6) t src)
      (gaugeRow ((r.val+rotationDelta)%6) ((t+1)%240) dst)=true

/-- 8-start to16-start at r=0, with width increased by one; proved in GaugePhysical. -/
def ForwardPhysicalObligation : Prop := EdgeTransport 142 1

/-- 16-start to8-start at r=1, with width increased by one; proved in GaugePhysical. -/
def ReversePhysicalObligation : Prop := EdgeTransport 62 5

/-- Complete 240-row transport proposition, proved in GaugeCycle. -/
def CycleTransport (shift rotationDelta : Nat) : Prop :=
  ∀ (r : Fin 6) (width : Nat) (rows : List (List Nat)),
    capsR r.val width rows=true →
    capsR ((r.val+rotationDelta)%6) (width+1)
      (gaugeRows ((r.val+rotationDelta)%6) shift rows)=true

#print axioms rawR_zero
#print axioms edgeR_zero
#print axioms capsR_zero
#print axioms gaugeRow_length
#print axioms gaugeRows_length
end W20ScalarGauge
