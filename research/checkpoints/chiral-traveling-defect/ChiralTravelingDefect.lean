import P196.FoldedCarryTransducer.Definitions

/-!
SOURCE ONLY: the finite theorem below uses the unchanged original
Transition and emit; Lean 4.19 kernel execution has not yet been obtained.
An independent integer-arithmetic verifier checked these eight rows.

Two local traveling defects between p3 chiral bodies. Not a positive
finite decimal seed: exterior initial and true Terminal remain unproved.

A row (A,C,B) denotes q_i = A[i mod 3] for i < 0, C[i] for
0 <= i < C.length, B[i mod 3] otherwise. Indices are integers.
First cycle:
G (0,9,18) | (5,5) | (9,0,18)
F (9,10,8) | (14,10,14) | (8,10,9)
G (0,18,9) | (2) | (0,9,18)
F (10,9,8) | (12,12) | (9,10,8)
Second cycle:
G (18,9,0) | (13,13) | (9,18,0)
F (9,8,10) | (4,8,4) | (10,8,9)
G (18,0,9) | (16) | (18,9,0)
F (8,9,10) | (6,6) | (9,8,10)

For both cycles the shifts are (0,1,0,0): the emitted q at i is
the next row's q at i-shift. Thus every 4 clocks translate one
folded pair; 12 clocks translate a full p3 tile. This is exactly
the halfwidth gain for two growth steps per 4 clocks.

All rows have no adjacent 9s. Consequently both actual carries
are determined by the closest non-9 in at most two sites (left
incoming excludes i, right outgoing includes i). The G delay is
(q_(i-1)+high_i)%10. Each checked window is [-6,C.length+6).
Outside that interval the input and shifted output are periodic
with period 3; all three residue classes occur inside the relevant
end of the window, with their carry-determining neighborhoods
also entirely in the periodic region. Hence the eight finite
checks certify all integer columns, not just a sampled orbit.
Induction repeats the local cycle. An actual finite exterior
and center must still be attached with the correct initial and
Terminal. In particular this is not a decimal existence theorem.
-/

namespace Fusion196.ChiralTravelingDefect
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Row where
  q : List Nat
  out : List Nat
  ports : List State

def rows : List Row := [
  ⟨[0,9,18,0,9,18,5,5,18,9,0,18,9,0],[9,10,8,9,10,8,14,10,14,8,10,9,8,10],[⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,0,5,true⟩,⟨1,0,1,6,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩]⟩,
  ⟨[9,10,8,9,10,8,14,10,14,8,10,9,8,10,9],[9,0,18,9,0,18,9,2,9,18,0,9,18,0,9],[⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩]⟩,
  ⟨[0,18,9,0,18,9,2,9,18,0,9,18,0],[10,9,8,10,9,8,12,12,8,9,10,8,9],[⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,3,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩]⟩,
  ⟨[10,9,8,10,9,8,12,12,8,9,10,8,9,10],[0,9,18,0,9,18,5,5,18,9,0,18,9,0],[⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩]⟩,
  ⟨[18,9,0,18,9,0,13,13,0,9,18,0,9,18],[9,8,10,9,8,10,4,8,4,10,8,9,10,8],[⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,1,4,true⟩,⟨1,1,0,3,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩]⟩,
  ⟨[9,8,10,9,8,10,4,8,4,10,8,9,10,8,9],[9,18,0,9,18,0,9,16,9,0,18,9,0,18,9],[⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩]⟩,
  ⟨[18,0,9,18,0,9,16,9,0,18,9,0,18],[8,9,10,8,9,10,6,6,10,9,8,10,9],[⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,8,true⟩,⟨1,0,1,1,true⟩,⟨1,0,1,0,true⟩,⟨1,1,0,6,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩,⟨1,1,0,9,true⟩,⟨1,0,1,1,true⟩,⟨1,1,0,8,true⟩]⟩,
  ⟨[8,9,10,8,9,10,6,6,10,9,8,10,9,8],[18,9,0,18,9,0,13,13,0,9,18,0,9,18],[⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,1,0,-1,true⟩,⟨0,0,1,-1,true⟩]⟩
]

def row (i : Fin 8) : Row := rows.getD i.val ⟨[],[],[]⟩

def Good (r : Row) : Prop :=
  r.q.length = r.out.length ∧ r.ports.length = r.q.length + 1 ∧
  ∀ i : Fin r.q.length,
    let s := r.ports.getD i.val (initial 0)
    let t := r.ports.getD (i.val+1) (initial 0)
    let x := r.q.getD i.val 0
    Transition s x t ∧ emit s x t.high = r.out.getD i.val 0

instance (r : Row) : Decidable (Good r) := by
  unfold Good
  infer_instance

theorem all_good : ∀ i : Fin 8, Good (row i) := by decide

#print axioms all_good
end Fusion196.ChiralTravelingDefect
