import ReducedPeriod4Front

namespace ReducedPeriod4Front.HeadBoundary
open ReducedPeriod4Front
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def head (t : Nat) : List Nat :=
  [[1,1],[5,4],[4,9],[3,7]].getD (t%4) []

/-- The actual end columns of the affine map have the +2 low constant
and the +1 high constant. These are not ordinary interior columns. -/
def outerEpoch (w : List Nat) (e h : Nat) : Nat × List Nat :=
  let p := w.map decPair
  let first := p.getD 0 (0,0)
  let left := (first.1+2)::List.zipWith (fun x y : Nat × Nat => x.1+y.1) p p.tail
  let right := (first.2+1)::List.zipWith (fun x y : Nat × Nat => x.2+y.2) p p.tail
  let low := (scan left 0).map Prod.fst
  let hi := (scan right.reverse e).reverse
  let q := List.zipWith (·+·) low (hi.map Prod.fst)
  let al := (scan q 0).map Prod.snd
  let ar := ((scan q.reverse h).map Prod.snd).reverse
  let out := (List.range q.length).map fun i =>
    let v := q.getD i 0
    encPair (v-9*(ar.getD i 0)) (v-9*(al.getD i 0))
  ((hi.getD 0 (0,0)).2,out)

def retain (w : List Nat) (out : Nat × List Nat) : Nat × List Nat :=
  (out.1,out.2.take (w.length-4))

def stable (w : List Nat) : Bool :=
  (List.range 4).all fun b =>
    retain w (outerEpoch w (b/2) (b%2)) == retain w (outerEpoch w 0 0)

/-- If the head calendar is violated the necessary original condition
fails. Otherwise require an ordinary B defect after four epochs. -/
def check (h r t : Nat) (w : List Nat) : Nat → Bool
  | 0 => (List.range 9).any fun j =>
      decide (2 ≤ j) && w.getD j 12 != bulk 0 (r+j)
  | n+1 =>
      let o := retain w (outerEpoch w 0 0)
      stable w &&
      (if o.1 != 0 || o.2.take 2 != head (h+t+1) then true
       else check h r (t+1) o.2 n)

def initial (h r : Nat) : List Nat :=
  head h ++ (List.range 42).map (fun j => bulk 0 (r+j+2))

theorem all_short_exteriors :
    ∀ (h r : Fin 4), check h.val r.val 0 (initial h.val r.val) 4 = true := by decide +kernel

#print axioms all_short_exteriors
end ReducedPeriod4Front.HeadBoundary
