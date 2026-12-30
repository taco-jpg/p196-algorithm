import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Exact renamed original definitions from rejected source
0409b0c9ec81d5354785f993bee2b12bd199d83b.
These local counterexamples do not assert a caps construction. -/
namespace W20ScalarT240.Terminal2ElevenFourThirteenLowEighthRejected0409
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def pValue (p : Fin 2) : Nat := if p.val=0 then 4 else 13
def uValue (u : Fin 2) : Nat := if u.val=0 then 11 else 15
def row3 (p u n a : Nat) : List Nat :=
  (step 2 [3,9,11,p,1,9,u,n] a).take 8
def row4 (p u n a b : Nat) : List Nat :=
  (step 3 (row3 p u n a) b).take 8
def row5 (p u n a b c : Nat) : List Nat :=
  (step 4 (row4 p u n a b) c).take 7

def Gates (p u n a b c : Nat) : Prop :=
  (row3 p u n a).take 7=[9,13,1,6,5,11,if u=11 then 1 else 5] ∧
  (row4 p u n a b).take 7=[0,7,3,12,11,2,if u=11 then 3 else 12] ∧
  (row5 p u n a b c).take 6=[7,10,6,5,4,5]

def SourcePort (u n : Nat) : Prop :=
  (u=11 ∧ (n=0 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=9 ∨ n=12 ∨ n=13 ∨ n=14)) ∨
  (u=15 ∧ (n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=8 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=17 ∨ n=18))

private instance gatesDecidable (p u n a b c : Nat) : Decidable (Gates p u n a b c) := by
  unfold Gates
  infer_instance
private instance portDecidable (u n : Nat) : Decidable (SourcePort u n) := by
  unfold SourcePort
  infer_instance


theorem row3_witness :
    row3 4 11 2 0=[9,13,1,6,5,11,1,4] := by
  decide +kernel

theorem row4_witness :
    row4 4 11 2 0 0=[0,7,3,12,11,2,3,8] := by
  decide +kernel

theorem row5_witness :
    row5 4 11 2 0 0 0=[7,10,6,5,4,5,11] := by
  decide +kernel

theorem gates_witness : Gates 4 11 2 0 0 0 := by
  decide +kernel

theorem source_port_false : ¬SourcePort 11 2 := by
  decide

theorem eighth_upper_false :
    ¬(row5 4 11 2 0 0 0).getD 6 0≤8 := by
  decide +kernel

theorem old_finite_eighth_false :
    ¬(∀ p u : Fin 2, ∀ n : Fin 19, ∀ a b c : Fin 2,
      Gates (pValue p) (uValue u) n.val a.val b.val c.val →
      SourcePort (uValue u) n.val ∧
      2≤(row5 (pValue p) (uValue u) n.val a.val b.val c.val).getD 6 0 ∧
      (row5 (pValue p) (uValue u) n.val a.val b.val c.val).getD 6 0≤8) := by
  intro old
  have bad := old 0 0 2 0 0 0 gates_witness
  exact source_port_false bad.1

theorem old_finite_width_eight_false :
    ¬(∀ k : Fin 3, ∀ p u : Fin 2, ∀ a b c : Fin 2,
      Gates (pValue p) (uValue u) (scalar (80*k.val+2)) a.val b.val c.val →
      (row3 (pValue p) (uValue u) (scalar (80*k.val+2)) a.val).getD 7 0=
        scalar (80*k.val+3) →
      False) := by
  intro old
  exact old 1 0 0 0 0 0 gates_witness (by decide +kernel)

#print axioms row3_witness
#print axioms row4_witness
#print axioms row5_witness
#print axioms gates_witness
#print axioms source_port_false
#print axioms eighth_upper_false
#print axioms old_finite_eighth_false
#print axioms old_finite_width_eight_false
end W20ScalarT240.Terminal2ElevenFourThirteenLowEighthRejected0409
