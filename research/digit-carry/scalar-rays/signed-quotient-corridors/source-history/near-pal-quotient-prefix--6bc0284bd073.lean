import Std.Tactic

/-!
Finite prefix certificate for the signed quotient near-palindrome gate.
The two outer pair labels of K have alphabet 0..9 equal, 10=(0,9),
11=(9,0), in units/high orientation. The leading pair may be 1..10.
The actual arithmetic adapter is separate: the finite theorem proves that
no 11 successive transitions in this necessary prefix relation exist.
-/

namespace P196.NearPalQuotientPrefix

abbrev State := Fin 120
abbrev Bit := Fin 2
abbrev Signed := Fin 3

def fstLabel (s : State) : Nat := s.val / 12 + 1
def sndLabel (s : State) : Nat := s.val % 12

def lo (x : Nat) : Nat := if x < 10 then x else if x = 10 then 0 else 9
def hi (x : Nat) : Nat := if x < 10 then x else if x = 10 then 9 else 0

def sg (x : Signed) : Int := (x.val : Int) - 1

def label (a b : Int) : Nat :=
  if 0 ≤ a ∧ a ≤ 9 ∧ 0 ≤ b ∧ b ≤ 9 then
    if a = b then a.toNat
    else if a = 0 ∧ b = 9 then 10
    else if a = 9 ∧ b = 0 then 11
    else 12
  else 12

def encode (a b : Nat) : Option State :=
  if h : 1 ≤ a ∧ a ≤ 10 ∧ b < 12 then
    some ⟨12 * (a - 1) + b, by omega⟩
  else none

/-- h is the unknown inward multiplication carry. δ is the additional
width shift beyond the symmetric raw width m+g. u,v are the two reflected
signed-normalization incoming carries; in the shifted case v is unused. -/
def next (s : State) (h δ : Bit) (u v : Signed) : Option State :=
  let a := lo (fstLabel s)
  let b := lo (sndLabel s)
  let A := hi (fstLabel s)
  let B := hi (sndLabel s)
  let c2 := (a + b) / 10
  let h0 := (A + B + h.val) / 10
  let g := (A + h0) / 10
  let q0 := a + if g = 0 then A else 0
  let q1 := b + if g = 0 then B else A
  let k0 := if g = 0 then h0 else 1
  let k1 := if g = 0 then h.val else h0
  let r0 : Int := (q0 : Int) - 9 * (k0 : Int)
  let carry1 := r0 / 10
  let d0 := r0 - 10 * carry1
  let r1 : Int := (q1 : Int) - 9 * (k1 : Int) + carry1
  let d1 := r1 - 10 * (r1 / 10)
  if δ.val = 0 then
    encode (label d0 ((q0 : Int) + sg u))
      (label d1 ((q1 : Int) - 9 * (c2 : Int) + sg v - 10 * sg u))
  else if g = 0 then
    encode (label d0 1) (label d1 ((q0 : Int) + sg u - 10))
  else none

def rankTable : List Nat := [3,8,7,6,1,7,0,0,2,0,2,3,2,2,7,1,1,6,0,5,0,0,6,2,1,1,1,1,1,1,1,0,0,0,1,1,1,1,1,1,1,6,0,0,0,0,5,1,0,0,0,0,4,9,0,0,0,4,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,10,9,8,3,9,2,2,4,5,4,6,4,9,8,7,2,8,1,1,3,4,5]

def rank (s : State) : Nat := rankTable.getD s.val 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem rank_bound_all : ∀ s : State, rank s ≤ 10 := by decide

def check (s : State) (h δ : Bit) (u v : Signed) : Bool :=
  match next s h δ u v with
  | none => true
  | some t => decide (rank t < rank s)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem check_all : ∀ (s : State) (h δ : Bit) (u v : Signed),
    check s h δ u v = true := by decide

theorem descent_all :
    ∀ (s : State) (h δ : Bit) (u v : Signed),
      match next s h δ u v with
      | none => True
      | some t => rank t < rank s := by
  intro s h δ u v
  have hc := check_all s h δ u v
  cases e : next s h δ u v with
  | none => trivial
  | some t =>
    simpa [check, e] using hc

theorem descent {s t : State} {h δ : Bit} {u v : Signed}
    (e : next s h δ u v = some t) : rank t < rank s := by
  have hD := descent_all s h δ u v
  rw [e] at hD
  exact hD

theorem no_eleven (S : Nat → State) (H D : Nat → Bit)
    (U V : Nat → Signed)
    (h : ∀ i, i < 11 → next (S i) (H i) (D i) (U i) (V i) = some (S (i+1))) :
    False := by
  have B : ∀ i, i ≤ 11 → rank (S i) + i ≤ rank (S 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hd := descent (h i (by omega))
      have he := ih (by omega)
      omega
  have h0 := rank_bound_all (S 0)
  have h11 := B 11 (by omega)
  omega

#print axioms rank_bound_all
#print axioms descent_all
#print axioms no_eleven

end P196.NearPalQuotientPrefix
