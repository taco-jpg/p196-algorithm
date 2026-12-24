import P196.N152CarrySeparation.CarrySeparation
import Lean.Elab.Tactic.Omega

/-! Finite checks on the complete physical right-prefix operator.
The input data may be produced by any program: neither saved adjacency
lists nor the producer's pruning computation are proof assumptions. -/
namespace N228SpatialEightB.PrefixCertificates
open N152CarrySeparation

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Only the fields occurring in the exact retained-prefix equation. -/
structure Row where
  source : List Nat
  lowIn : Nat
  highLeft : List Nat
  target : List Nat
  deriving DecidableEq, Repr

def raw (r : Row) (A : List Nat) (z b : Nat) : List Nat :=
  let Q := r.source ++ A ++ [z]
  List.zipWith (·+·) (digits Q r.lowIn)
    (r.highLeft ++ (digits Q.reverse b).reverse)

/-- A successful result retains the complete target border and exactly
the requested free prefix. No guard or suffix hypothesis is added. -/
def step (r : Row) (k : Nat) (A : List Nat) (z b : Nat) : Option (List Nat) :=
  let C := (raw r A z b).take (r.target.length+k)
  let B := C.drop r.target.length
  if C=r.target++B ∧ B.length=k then some B else none

theorem step_of_equation (r : Row) (k : Nat) (A B : List Nat) (z b : Nat)
    (hB : B.length=k)
    (he : (raw r A z b).take (r.target.length+k)=r.target++B) :
    step r k A z b=some B := by
  unfold step
  rw [he]
  simp only [List.drop_left,hB,and_self,ite_true]

/-- A total lookup; no balance, sorting, uniqueness or encoding theorem
is assumed by the checker. Every inequality uses this same function. -/
inductive PotentialTree where
  | empty
  | node (key value : Nat) (left right : PotentialTree)
  deriving Repr

def PotentialTree.get : PotentialTree → Nat → Nat
  | .empty, _ => 0
  | .node key value left right, x =>
      if x=key then value else if x<key then left.get x else right.get x

def code (A : List Nat) : Nat := A.foldl (fun n a => 19*n+a) 0

structure Labels where
  prior : List (List Nat)
  kept : List (List Nat)
  values : PotentialTree

def potential (L : Labels) (A : List Nat) : Nat := L.values.get (code A)

/-- The target must have its already-verified shorter prefix. This is
the only hierarchical restriction used when checking a local edge. -/
def edgeCheckB (r : Row) (k M : Nat) (S T : Labels)
    (A : List Nat) (z b : Nat) : Bool :=
  match step r (k+1) A z b with
  | none => true
  | some B =>
      if B.take k ∈ T.prior then
        decide (potential T B ≤ potential S A ∧
          (potential S A=M ∨ potential T B<potential S A))
      else true

/-- All nineteen next coefficients and both actual omitted-tail carry
values are checked, including source candidates with no outgoing edge. -/
def nodeCheckB (r : Row) (k M : Nat) (S T : Labels) (A : List Nat) : Bool :=
  decide (potential S A=M → A ∈ S.kept) &&
    (List.range 19).all (fun z =>
      (List.range 2).all (fun b => edgeCheckB r k M S T A z b))

def rowCheckB (r : Row) (k M : Nat) (S T : Labels) : Bool :=
  S.prior.all (fun p =>
    (List.range 19).all (fun a => nodeCheckB r k M S T (p++[a])))

theorem rowCheckB_sound (r : Row) (k M : Nat) (S T : Labels)
    (hc : rowCheckB r k M S T=true)
    (p : List Nat) (hp : p ∈ S.prior) (a z : Fin 19) (b : Fin 2)
    (B : List Nat) (hB : B.length=k+1) (ht : B.take k ∈ T.prior)
    (he : (raw r (p++[a.val]) z.val b.val).take (r.target.length+(k+1))=
      r.target++B) :
    potential T B ≤ potential S (p++[a.val]) ∧
    (potential S (p++[a.val])=M ∨ potential T B<potential S (p++[a.val])) ∧
    (potential S (p++[a.val])=M → p++[a.val] ∈ S.kept) := by
  have hc0 := List.all_eq_true.mp hc p hp
  have hc1 := List.all_eq_true.mp hc0 a.val (List.mem_range.mpr a.isLt)
  have hn := Bool.and_eq_true_iff.mp hc1
  have hk : potential S (p++[a.val])=M → p++[a.val] ∈ S.kept :=
    of_decide_eq_true hn.1
  have hz := List.all_eq_true.mp hn.2 z.val (List.mem_range.mpr z.isLt)
  have hb := List.all_eq_true.mp hz b.val (List.mem_range.mpr b.isLt)
  have hs := step_of_equation r (k+1) (p++[a.val]) B z.val b.val hB he
  simp only [edgeCheckB,hs,ht,ite_true] at hb
  have hd := of_decide_eq_true hb
  exact ⟨hd.1,hd.2,hk⟩

#print axioms step_of_equation
#print axioms rowCheckB_sound
end N228SpatialEightB.PrefixCertificates
