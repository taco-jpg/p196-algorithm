import P196.Boundaries.Scalar240.OuterColumns.OuterThird49

/-!
Necessary support certificate; acceptance is recorded by the canonical gate.
Joint original-prefix support from53 through61, independently at offsets0,80,160.
The finite checks reuse the accepted OuterThird49.prefixChainB.
The phase53 second-domain premise is discharged by the physical consumer.
No diagnostic or cap search is executed by this source.
-/
namespace W20ScalarT240.OuterJoint53To61
open ExceptionalPrefix
open OuterThird51 (prefixNext)
open OuterThird49 (prefixChainB)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def third10 : List Nat := [0,1,2,4,5,6,7]
def third14 : List Nat := [10,11,12,14,15,16,17]

def JointPair (y z : Nat) : Prop :=
  (y=10 ∧ z ∈ third10) ∨ (y=14 ∧ z ∈ third14)

private theorem checked10_53 : ∀ z : Fin 19,
    prefixChainB 8 53 [12,10,z.val]=true → z.val ∈ third10 := by
  decide +kernel

private theorem checked10_133 : ∀ z : Fin 19,
    prefixChainB 8 133 [12,10,z.val]=true → z.val ∈ third10 := by
  decide +kernel

private theorem checked10_213 : ∀ z : Fin 19,
    prefixChainB 8 213 [12,10,z.val]=true → z.val ∈ third10 := by
  decide +kernel

private theorem checked14_53 : ∀ z : Fin 19,
    prefixChainB 8 53 [12,14,z.val]=true → z.val ∈ third14 := by
  decide +kernel

private theorem checked14_133 : ∀ z : Fin 19,
    prefixChainB 8 133 [12,14,z.val]=true → z.val ∈ third14 := by
  decide +kernel

private theorem checked14_213 : ∀ z : Fin 19,
    prefixChainB 8 213 [12,14,z.val]=true → z.val ∈ third14 := by
  decide +kernel

private theorem checked10_all (k : Fin 3) (z : Fin 19) :
    prefixChainB 8 (53+80*k.val) [12,10,z.val]=true →
      z.val ∈ third10 := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact checked10_53 z
  · exact checked10_133 z
  · exact checked10_213 z

private theorem checked14_all (k : Fin 3) (z : Fin 19) :
    prefixChainB 8 (53+80*k.val) [12,14,z.val]=true →
      z.val ∈ third14 := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact checked14_53 z
  · exact checked14_133 z
  · exact checked14_213 z

/-- Necessary joint support, conditional on the separately established
phase53 second-domain. No surviving pair is claimed to extend to a cap. -/
theorem pair_of_chain (k : Fin 3) (y z : Nat)
    (hy : y=10 ∨ y=14) (hz : z≤18)
    (h : prefixChainB 8 (53+80*k.val) [12,y,z]=true) :
    JointPair y z := by
  rcases hy with rfl | rfl
  · exact Or.inl ⟨rfl,checked10_all k ⟨z,by omega⟩ h⟩
  · exact Or.inr ⟨rfl,checked14_all k ⟨z,by omega⟩ h⟩

/- The following assembly helpers copy the accepted OuterThird49 interface;
they are proof scaffolding, not separate new arithmetic results. -/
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

private theorem chain_step (n t c : Nat) (src dst : List Nat)
    (h : partialEdgeB t src dst c=true)
    (g : dst.getD 0 0 ∈ headDomain (t+1))
    (hn : prefixChainB n (t+1) dst=true) :
    prefixChainB (n+1) t src=true := by
  have hc := carry_bound t c src dst h
  have hc_cases : c=0 ∨ c=1 := by omega
  simp only [prefixChainB]
  apply List.any_eq_true.mpr
  refine ⟨c, ?_, ?_⟩
  · rcases hc_cases with rfl | rfl <;> simp
  · rw [next_of_edge t c src dst h]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h,g⟩,hn⟩

private theorem chain_step_at (n a b c : Nat) (src dst : List Nat)
    (h : partialEdgeB (a+b) src dst c=true)
    (g : dst.getD 0 0 ∈ headDomain (a+1+b))
    (hn : prefixChainB n (a+1+b) dst=true) :
    prefixChainB (n+1) (a+b) src=true := by
  apply chain_step n (a+b) c src dst h
  · simpa only [Nat.add_right_comm a b 1] using g
  · simpa only [Nat.add_right_comm a b 1] using hn

/-- Eight shared original prefix edges imply the same joint support.
All intermediate words, high exits, crops and target heads remain explicit. -/
theorem pair_domain_eight_edges (k : Fin 3) (y z : Nat)
    (hy : y=10 ∨ y=14) (hz : z≤18)
    (p1 p2 p3 p4 p5 p6 p7 p8 : List Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (h0 : partialEdgeB (53+80*k.val) [12,y,z] p1 c0=true)
    (h1 : partialEdgeB (54+80*k.val) p1 p2 c1=true)
    (h2 : partialEdgeB (55+80*k.val) p2 p3 c2=true)
    (h3 : partialEdgeB (56+80*k.val) p3 p4 c3=true)
    (h4 : partialEdgeB (57+80*k.val) p4 p5 c4=true)
    (h5 : partialEdgeB (58+80*k.val) p5 p6 c5=true)
    (h6 : partialEdgeB (59+80*k.val) p6 p7 c6=true)
    (h7 : partialEdgeB (60+80*k.val) p7 p8 c7=true)
    (g1 : p1.getD 0 0 ∈ headDomain (54+80*k.val))
    (g2 : p2.getD 0 0 ∈ headDomain (55+80*k.val))
    (g3 : p3.getD 0 0 ∈ headDomain (56+80*k.val))
    (g4 : p4.getD 0 0 ∈ headDomain (57+80*k.val))
    (g5 : p5.getD 0 0 ∈ headDomain (58+80*k.val))
    (g6 : p6.getD 0 0 ∈ headDomain (59+80*k.val))
    (g7 : p7.getD 0 0 ∈ headDomain (60+80*k.val))
    (g8 : p8.getD 0 0 ∈ headDomain (61+80*k.val)) :
    JointPair y z := by
  have s7 := chain_step_at 0 60 (80*k.val) c7 p7 p8 h7 g8 rfl
  have s6 := chain_step_at 1 59 (80*k.val) c6 p6 p7 h6 g7 s7
  have s5 := chain_step_at 2 58 (80*k.val) c5 p5 p6 h5 g6 s6
  have s4 := chain_step_at 3 57 (80*k.val) c4 p4 p5 h4 g5 s5
  have s3 := chain_step_at 4 56 (80*k.val) c3 p3 p4 h3 g4 s4
  have s2 := chain_step_at 5 55 (80*k.val) c2 p2 p3 h2 g3 s3
  have s1 := chain_step_at 6 54 (80*k.val) c1 p1 p2 h1 g2 s2
  have s0 := chain_step_at 7 53 (80*k.val) c0 [12,y,z] p1 h0 g1 s1
  exact pair_of_chain k y z hy hz s0

#print axioms pair_of_chain
#print axioms pair_domain_eight_edges
end W20ScalarT240.OuterJoint53To61
