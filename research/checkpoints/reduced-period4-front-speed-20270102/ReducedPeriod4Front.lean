import Std
namespace ReducedPeriod4Front
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/- Codes 0..9 are matched, 10=(0,9), 11=(9,0); low digit first.
   Code 12 is invalid, and is never a legal tip. -/
def decPair (i : Nat) : Nat × Nat :=
  if i < 10 then (i,i) else if i = 10 then (0,9) else (9,0)
def encPair (a b : Nat) : Nat :=
  if a = b ∧ a ≤ 9 then a
  else if a = 0 ∧ b = 9 then 10
  else if a = 9 ∧ b = 0 then 11 else 12

def bulk (t r : Nat) : Nat :=
  ([[5,4,4,5],[0,10,9,11],[1,1,8,8],[11,6,10,3]].getD (t%4) []).getD (r%4) 12

def scan : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | x::xs, c => let v := x+c; (v%10,v/10)::scan xs (v/10)

def evolve (w : List Nat) (prev c a e h : Nat) : List Nat :=
  let p := (prev::w).map decPair
  let left := List.zipWith (fun x y : Nat × Nat => x.1+y.1) p p.tail
  let right := List.zipWith (fun x y : Nat × Nat => x.2+y.2) p p.tail
  let l := (scan left c).map Prod.fst
  let r := ((scan right.reverse e).map Prod.fst).reverse
  let q := List.zipWith (·+·) l r
  let al := (scan q a).map Prod.snd
  let ar := ((scan q.reverse h).map Prod.snd).reverse
  (List.range q.length).map fun i =>
    let v := q.getD i 0
    encPair (v-9*(ar.getD i 0)) (v-9*(al.getD i 0))

/-- A strict column resets its outgoing carry independently of its incoming bit. -/
theorem strict_reset (q a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hq : q ≤ 18) (hs : q ≠ 9) :
    (q+a)/10 = (q+b)/10 := by omega

def code (r x y : Nat) := (r*12+x)*12+y
def retreat : Nat := 3456
def encode (d s : Nat) := 576*d+s
def dOf (e : Nat) := e/576
def target (e : Nat) := e%576

def firstWindow (t r x y z b : Nat) : List Nat :=
  evolve (y::x::(List.range 24).map (fun j => bulk t (r+j+1))) z (b/2) (b%2) 0 0

def secondWindow (o : List Nat) (c : Nat) : List Nat :=
  evolve ((o.drop 1).take 18) (o.getD 0 12) (c/2) (c%2) 0 0

def lastDiff (t r : Nat) (a : List Nat) : Nat :=
  (List.range 11).foldl
    (fun k j => if a.getD j 12 = bulk (t+2) (r+j) then k else j+1) 0

def localEdges (t r : Nat) (a : List Nat) : List Nat :=
  let p := lastDiff t r a
  if p=0 then [retreat]
  else if p=1 then (List.range 12).map fun u => encode 0 (code r (a.getD 0 12) u)
  else
    let d := p-1
    [encode d (code ((r+d)%4) (a.getD d 12) (a.getD (d-1) 12))]

def unique (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => if acc.contains x then acc else x::acc) []

/-- The two independent low-port bits in each epoch are arbitrary.
    There is no temporal assumption about the exterior. -/
def row (t s : Nat) : List Nat :=
  let r := s/144
  let x := (s/12)%12
  let y := s%12
  if x=bulk t r then [] else unique <|
    (List.range 12).flatMap fun z =>
    (List.range 4).flatMap fun b =>
      let o := firstWindow t r x y z b
      (List.range 4).flatMap fun c => localEdges t r (secondWindow o c)

def slowSource (s : Nat) : Bool :=
  [code 1 2 0, code 1 2 5, code 3 7 4, code 3 7 9].contains s

def fourCheck (s : Nat) : Bool :=
  (row 0 s).all fun a =>
    a != retreat && decide (1 ≤ dOf a ∧ dOf a ≤ 4 ∧ target a < 576) &&
      (row 2 (target a)).all fun b =>
        let d := dOf a+dOf b
        b != retreat && decide (2 ≤ d ∧ d ≤ 7 ∧ target b < 576) &&
          (d != 2 || (slowSource s && !slowSource (target b)))

def residueCheck (r : Nat) : Bool :=
  (List.range 144).all fun s => fourCheck (144*r+s)

/- Finite local certificate obligations. These computations must be
   compiled and audited in the pinned toolchain before acceptance.
   Splitting by residue avoids a single monolithic decision. -/
theorem residue0 : residueCheck 0 = true := by decide +kernel
theorem residue1 : residueCheck 1 = true := by decide +kernel
theorem residue2 : residueCheck 2 = true := by decide +kernel
theorem residue3 : residueCheck 3 = true := by decide +kernel

/-- Arithmetic lifting of the local minimum speed and nonconsecutive
    minimum-speed edges to an unbounded separation obstruction.
    k indexes B checkpoints (four GF epochs per checkpoint). -/
theorem pair_advance (f : Nat → Nat)
    (h : ∀ k, f k+2 ≤ f (k+1))
    (hs : ∀ k, ¬(f (k+1)=f k+2 ∧ f (k+2)=f (k+1)+2))
    (k : Nat) : f k+5 ≤ f (k+2) := by
  have h1 := h k
  have h2 := h (k+1)
  have h3 := hs k
  omega

theorem accumulated_advance (f : Nat → Nat)
    (h : ∀ k, f k+2 ≤ f (k+1))
    (hs : ∀ k, ¬(f (k+1)=f k+2 ∧ f (k+2)=f (k+1)+2))
    (n : Nat) : f 0+5*n ≤ f (2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := pair_advance f h hs (2*n)
    have he : 2*(n+1)=2*n+2 := by omega
    rw [he]
    omega

theorem no_infinite_separation (f : Nat → Nat) (h0 : Nat)
    (h : ∀ k, f k+2 ≤ f (k+1))
    (hs : ∀ k, ¬(f (k+1)=f k+2 ∧ f (k+2)=f (k+1)+2))
    (hw : ∀ k, f k ≤ h0+2*k) : False := by
  have ha := accumulated_advance f h hs (h0+1)
  have hb := hw (2*(h0+1))
  omega

#print axioms strict_reset
#print axioms residue0
#print axioms residue1
#print axioms residue2
#print axioms residue3
#print axioms pair_advance
#print axioms accumulated_advance
#print axioms no_infinite_separation
end ReducedPeriod4Front
