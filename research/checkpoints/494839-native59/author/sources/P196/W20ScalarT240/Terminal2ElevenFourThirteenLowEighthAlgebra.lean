import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal2ElevenFourThirteenLowEighth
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

theorem finite_eighth :
    ∀ p u : Fin 2, ∀ n : Fin 19, ∀ a b c : Fin 2,
      Gates (pValue p) (uValue u) n.val a.val b.val c.val →
      (row5 (pValue p) (uValue u) n.val a.val b.val c.val).getD 6 0≤8 →
      SourcePort (uValue u) n.val ∧
      2≤(row5 (pValue p) (uValue u) n.val a.val b.val c.val).getD 6 0 ∧
      (row5 (pValue p) (uValue u) n.val a.val b.val c.val).getD 6 0≤8 := by
  decide

theorem eighth_values (p u n : Nat) (hp : p=4 ∨ p=13)
    (hu : u=11 ∨ u=15) (hn : n≤18) (a b c : Fin 2)
    (gates : Gates p u n a.val b.val c.val)
    (upper : (row5 p u n a.val b.val c.val).getD 6 0≤8) :
    SourcePort u n ∧
    2≤(row5 p u n a.val b.val c.val).getD 6 0 ∧
    (row5 p u n a.val b.val c.val).getD 6 0≤8 := by
  rcases hp with rfl | rfl <;> rcases hu with rfl | rfl
  · exact finite_eighth 0 0 ⟨n,by omega⟩ a b c gates upper
  · exact finite_eighth 0 1 ⟨n,by omega⟩ a b c gates upper
  · exact finite_eighth 1 0 ⟨n,by omega⟩ a b c gates upper
  · exact finite_eighth 1 1 ⟨n,by omega⟩ a b c gates upper

theorem finite_width_eight :
    ∀ k : Fin 3, ∀ p u : Fin 2, ∀ a b c : Fin 2,
      Gates (pValue p) (uValue u) (scalar (80*k.val+2)) a.val b.val c.val →
      (row5 (pValue p) (uValue u) (scalar (80*k.val+2)) a.val b.val c.val).getD 6 0≤8 →
      (row3 (pValue p) (uValue u) (scalar (80*k.val+2)) a.val).getD 7 0=
        scalar (80*k.val+3) →
      False := by
  decide

theorem source_width_eight_impossible (base p u n : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hp : p=4 ∨ p=13)
    (hu : u=11 ∨ u=15) (a b c : Fin 2)
    (gates : Gates p u n a.val b.val c.val)
    (upper : (row5 p u n a.val b.val c.val).getD 6 0≤8)
    (tail2 : n=scalar (base+2))
    (tail3 : (row3 p u n a.val).getD 7 0=scalar (base+3)) :
    False := by
  rw [tail2] at gates upper tail3
  rcases hb with rfl | rfl | rfl <;>
    rcases hp with rfl | rfl <;> rcases hu with rfl | rfl
  · exact finite_width_eight 0 0 0 a b c gates upper tail3
  · exact finite_width_eight 0 0 1 a b c gates upper tail3
  · exact finite_width_eight 0 1 0 a b c gates upper tail3
  · exact finite_width_eight 0 1 1 a b c gates upper tail3
  · exact finite_width_eight 1 0 0 a b c gates upper tail3
  · exact finite_width_eight 1 0 1 a b c gates upper tail3
  · exact finite_width_eight 1 1 0 a b c gates upper tail3
  · exact finite_width_eight 1 1 1 a b c gates upper tail3
  · exact finite_width_eight 2 0 0 a b c gates upper tail3
  · exact finite_width_eight 2 0 1 a b c gates upper tail3
  · exact finite_width_eight 2 1 0 a b c gates upper tail3
  · exact finite_width_eight 2 1 1 a b c gates upper tail3

#print axioms finite_eighth
#print axioms eighth_values
#print axioms finite_width_eight
#print axioms source_width_eight_impossible

end W20ScalarT240.Terminal2ElevenFourThirteenLowEighth
