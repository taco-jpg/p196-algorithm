import P196.Boundaries.Scalar240.OuterColumns.OuterJoint53To61Finite

/-!
UNCOMPILED research source. This refines actual depth3 high-port histories.
Depth2 carries at54/56 are not fixed. The known joint pair and two middle
prefixes are explicit premises of the finite four-edge checker.
-/
namespace W20ScalarT240.OuterThird53Ports
open ExceptionalPrefix
open OuterThird51 (prefixNext)
open OuterJoint53To61 (JointPair)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Necessary depth3 high-port history, not a physical-cap witness. -/
def CarryHistory (z u v w : Nat) : Prop :=
  (z%10=0 ∧ v=0) ∨
  (z%10=1 ∧ u=0 ∧ v=1 ∧ w=0) ∨
  (z%10=2 ∧ v=1) ∨
  (z%10=4 ∧ u=1 ∧ v=0) ∨
  (z%10=5 ∧ v=u ∧ (u=1 → w=0)) ∨
  (z%10=6 ∧ u=1 ∧ v=1) ∨
  (z%10=7 ∧ u=0 ∧ v=1)

/-- Four SAME-prefix original edges. The two known middle prefixes and
actual second57 domain are retained, with no selected carry. -/
def fourPrefixB (b y z c0 c1 c2 c3 : Nat) : Bool :=
  let p0 := [12,y,z]
  let p1 := prefixNext (53+b) p0 c0
  let p2 := prefixNext (54+b) p1 c1
  let p3 := prefixNext (55+b) p2 c2
  let p4 := prefixNext (56+b) p3 c3
  (partialEdgeB (53+b) p0 p1 c0 &&
    decide (p1.getD 0 0∈headDomain (54+b))) &&
  (partialEdgeB (54+b) p1 p2 c1 &&
    decide (p2.getD 0 0∈headDomain (55+b))) &&
  (partialEdgeB (55+b) p2 p3 c2 &&
    decide (p3.getD 0 0∈headDomain (56+b))) &&
  (partialEdgeB (56+b) p3 p4 c3 &&
    decide (p4.getD 0 0∈headDomain (57+b))) &&
  decide (p2.take 2=[7,6]) &&
  decide (p3.take 2=[14,12]) &&
  decide (p4.getD 1 0=2 ∨ p4.getD 1 0=7 ∨ p4.getD 1 0=9)

/-- Computable decision dictionaries for the named relations. Keeping these
atoms folded in the six finite checks separates ordinary instance synthesis
from the unchanged kernel calculation. No mathematical predicate changes. -/
private instance decJointPair (y z : Nat) : Decidable (JointPair y z) := by
  unfold JointPair
  infer_instance

private instance decCarryHistory (z u v w : Nat) :
    Decidable (CarryHistory z u v w) := by
  unfold CarryHistory
  infer_instance

private theorem checked10_53 :
    ∀ z : Fin 19, ∀ c0 c1 c2 c3 : Fin 2,
      JointPair 10 z.val →
      fourPrefixB 0 10 z.val c0.val c1.val c2.val c3.val=true →
      CarryHistory z.val c0.val c2.val c3.val := by
  decide +kernel

private theorem checked10_133 :
    ∀ z : Fin 19, ∀ c0 c1 c2 c3 : Fin 2,
      JointPair 10 z.val →
      fourPrefixB 80 10 z.val c0.val c1.val c2.val c3.val=true →
      CarryHistory z.val c0.val c2.val c3.val := by
  decide +kernel

private theorem checked10_213 :
    ∀ z : Fin 19, ∀ c0 c1 c2 c3 : Fin 2,
      JointPair 10 z.val →
      fourPrefixB 160 10 z.val c0.val c1.val c2.val c3.val=true →
      CarryHistory z.val c0.val c2.val c3.val := by
  decide +kernel

private theorem checked14_53 :
    ∀ z : Fin 19, ∀ c0 c1 c2 c3 : Fin 2,
      JointPair 14 z.val →
      fourPrefixB 0 14 z.val c0.val c1.val c2.val c3.val=true →
      CarryHistory z.val c0.val c2.val c3.val := by
  decide +kernel

private theorem checked14_133 :
    ∀ z : Fin 19, ∀ c0 c1 c2 c3 : Fin 2,
      JointPair 14 z.val →
      fourPrefixB 80 14 z.val c0.val c1.val c2.val c3.val=true →
      CarryHistory z.val c0.val c2.val c3.val := by
  decide +kernel

private theorem checked14_213 :
    ∀ z : Fin 19, ∀ c0 c1 c2 c3 : Fin 2,
      JointPair 14 z.val →
      fourPrefixB 160 14 z.val c0.val c1.val c2.val c3.val=true →
      CarryHistory z.val c0.val c2.val c3.val := by
  decide +kernel

private theorem checked10_all (k : Fin 3) (z : Fin 19)
    (c0 c1 c2 c3 : Fin 2) (hpair : JointPair 10 z.val)
    (h : fourPrefixB (80*k.val) 10 z.val
      c0.val c1.val c2.val c3.val=true) :
    CarryHistory z.val c0.val c2.val c3.val := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact checked10_53 z c0 c1 c2 c3 hpair h
  · exact checked10_133 z c0 c1 c2 c3 hpair h
  · exact checked10_213 z c0 c1 c2 c3 hpair h

private theorem checked14_all (k : Fin 3) (z : Fin 19)
    (c0 c1 c2 c3 : Fin 2) (hpair : JointPair 14 z.val)
    (h : fourPrefixB (80*k.val) 14 z.val
      c0.val c1.val c2.val c3.val=true) :
    CarryHistory z.val c0.val c2.val c3.val := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact checked14_53 z c0 c1 c2 c3 hpair h
  · exact checked14_133 z c0 c1 c2 c3 hpair h
  · exact checked14_213 z c0 c1 c2 c3 hpair h

theorem history_of_check (k : Fin 3) (y z c0 c1 c2 c3 : Nat)
    (hpair : JointPair y z) (hz : z≤18)
    (b0 : c0≤1) (b1 : c1≤1) (b2 : c2≤1) (b3 : c3≤1)
    (h : fourPrefixB (80*k.val) y z c0 c1 c2 c3=true) :
    CarryHistory z c0 c2 c3 := by
  have hy : y=10 ∨ y=14 := by
    rcases hpair with hp | hp
    · exact Or.inl hp.1
    · exact Or.inr hp.1
  rcases hy with rfl | rfl
  · exact checked10_all k ⟨z,by omega⟩
      ⟨c0,by omega⟩ ⟨c1,by omega⟩ ⟨c2,by omega⟩ ⟨c3,by omega⟩ hpair h
  · exact checked14_all k ⟨z,by omega⟩
      ⟨c0,by omega⟩ ⟨c1,by omega⟩ ⟨c2,by omega⟩ ⟨c3,by omega⟩ hpair h

/- Reused accepted prefix interfaces; these helpers are not new arithmetic. -/
private theorem carry_bound (t c : Nat) (src dst : List Nat)
    (h : partialEdgeB t src dst c=true) : c≤1 := by
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

private theorem next_of_edge (t c : Nat) (src dst : List Nat)
    (h : partialEdgeB t src dst c=true) : prefixNext t src c=dst := by
  by_cases hm : advance t=1
  · simp only [partialEdgeB, hm, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at h
    simpa only [prefixNext, hm, ↓reduceIte] using h.2.2
  · simp only [partialEdgeB, hm, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at h
    simpa only [prefixNext, hm, ↓reduceIte] using h.2

theorem history_of_four_edges (k : Fin 3) (y z : Nat)
    (hpair : JointPair y z) (hz : z≤18)
    (p1 p2 p3 p4 : List Nat) (c0 c1 c2 c3 : Nat)
    (h0 : partialEdgeB (53+80*k.val) [12,y,z] p1 c0=true)
    (h1 : partialEdgeB (54+80*k.val) p1 p2 c1=true)
    (h2 : partialEdgeB (55+80*k.val) p2 p3 c2=true)
    (h3 : partialEdgeB (56+80*k.val) p3 p4 c3=true)
    (g1 : p1.getD 0 0∈headDomain (54+80*k.val))
    (g2 : p2.getD 0 0∈headDomain (55+80*k.val))
    (g3 : p3.getD 0 0∈headDomain (56+80*k.val))
    (g4 : p4.getD 0 0∈headDomain (57+80*k.val))
    (m2 : p2.take 2=[7,6]) (m3 : p3.take 2=[14,12])
    (last : p4.getD 1 0=2 ∨ p4.getD 1 0=7 ∨ p4.getD 1 0=9) :
    CarryHistory z c0 c2 c3 := by
  have b0 := carry_bound _ _ _ _ h0
  have b1 := carry_bound _ _ _ _ h1
  have b2 := carry_bound _ _ _ _ h2
  have b3 := carry_bound _ _ _ _ h3
  have ht : fourPrefixB (80*k.val) y z c0 c1 c2 c3=true := by
    dsimp only [fourPrefixB]
    rw [next_of_edge _ _ _ _ h0,next_of_edge _ _ _ _ h1,
      next_of_edge _ _ _ _ h2,next_of_edge _ _ _ _ h3]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨h0,g1⟩,⟨h1,g2⟩⟩,⟨h2,g3⟩⟩,⟨h3,g4⟩⟩,m2⟩,m3⟩,last⟩
  exact history_of_check k y z c0 c1 c2 c3 hpair hz b0 b1 b2 b3 ht

theorem high_port_of_history (z u v w : Nat) (h : CarryHistory z u v w)
    (hz : z%10=4 ∨ z%10=6) : u=1 := by
  unfold CarryHistory at h
  omega

theorem low_port_of_history (z u v w : Nat) (h : CarryHistory z u v w)
    (hz : z%10=1 ∨ z%10=7) : u=0 := by
  unfold CarryHistory at h
  omega

#print axioms history_of_check
#print axioms history_of_four_edges
#print axioms high_port_of_history
#print axioms low_port_of_history
end W20ScalarT240.OuterThird53Ports
