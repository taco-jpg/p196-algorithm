import P196.W20ScalarT240.OuterThird51Finite

/-! Four original shared-prefix edges classify the second coefficient
at53,133,213. The two retained relaxed traces are not complete caps. -/
namespace W20ScalarT240.OuterSecond53
open ExceptionalPrefix
open OuterThird51 (prefixNext)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def fourPrefixB (b y c0 c1 c2 c3 : Nat) : Bool :=
  let p0 := [12,y]
  let p1 := prefixNext (53+b) p0 c0
  let p2 := prefixNext (54+b) p1 c1
  let p3 := prefixNext (55+b) p2 c2
  let p4 := prefixNext (56+b) p3 c3
  (partialEdgeB (53+b) p0 p1 c0 &&
    decide (p1.getD 0 0 ∈ headDomain (54+b))) &&
  (partialEdgeB (54+b) p1 p2 c1 &&
    decide (p2.getD 0 0 ∈ headDomain (55+b))) &&
  (partialEdgeB (55+b) p2 p3 c2 &&
    decide (p3.getD 0 0 ∈ headDomain (56+b))) &&
  (partialEdgeB (56+b) p3 p4 c3 &&
    decide (p4.getD 0 0 ∈ headDomain (57+b)))

private theorem checked53 : ∀ y : Fin 19, ∀ c0 c1 c2 c3 : Fin 2,
    fourPrefixB 0 y.val c0.val c1.val c2.val c3.val=true →
      c2.val=0 ∧
      ((y.val=10 ∧ c0.val=0) ∨ (y.val=14 ∧ c0.val=1)) := by decide +kernel

private theorem checked133 : ∀ y : Fin 19, ∀ c0 c1 c2 c3 : Fin 2,
    fourPrefixB 80 y.val c0.val c1.val c2.val c3.val=true →
      c2.val=0 ∧
      ((y.val=10 ∧ c0.val=0) ∨ (y.val=14 ∧ c0.val=1)) := by decide +kernel

private theorem checked213 : ∀ y : Fin 19, ∀ c0 c1 c2 c3 : Fin 2,
    fourPrefixB 160 y.val c0.val c1.val c2.val c3.val=true →
      c2.val=0 ∧
      ((y.val=10 ∧ c0.val=0) ∨ (y.val=14 ∧ c0.val=1)) := by decide +kernel

private theorem checked_all (k : Fin 3) (y : Fin 19)
    (c0 c1 c2 c3 : Fin 2) :
    fourPrefixB (80*k.val) y.val c0.val c1.val c2.val c3.val=true →
      c2.val=0 ∧
      ((y.val=10 ∧ c0.val=0) ∨ (y.val=14 ∧ c0.val=1)) := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact checked53 y c0 c1 c2 c3
  · exact checked133 y c0 c1 c2 c3
  · exact checked213 y c0 c1 c2 c3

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


theorem trace_domain_four_edges (k : Fin 3) (y : Nat) (hy : y≤18)
    (p1 p2 p3 p4 : List Nat) (c0 c1 c2 c3 : Nat)
    (h0 : partialEdgeB (53+80*k.val) [12,y] p1 c0=true)
    (h1 : partialEdgeB (54+80*k.val) p1 p2 c1=true)
    (h2 : partialEdgeB (55+80*k.val) p2 p3 c2=true)
    (h3 : partialEdgeB (56+80*k.val) p3 p4 c3=true)
    (g1 : p1.getD 0 0∈headDomain (54+80*k.val))
    (g2 : p2.getD 0 0∈headDomain (55+80*k.val))
    (g3 : p3.getD 0 0∈headDomain (56+80*k.val))
    (g4 : p4.getD 0 0∈headDomain (57+80*k.val)) : c2=0 ∧
      ((y=10 ∧ c0=0) ∨ (y=14 ∧ c0=1)) := by
  have b0 := carry_bound _ _ _ _ h0
  have b1 := carry_bound _ _ _ _ h1
  have b2 := carry_bound _ _ _ _ h2
  have b3 := carry_bound _ _ _ _ h3
  have ht : fourPrefixB (80*k.val) y c0 c1 c2 c3=true := by
    dsimp only [fourPrefixB]
    rw [next_of_edge _ _ _ _ h0, next_of_edge _ _ _ _ h1,
      next_of_edge _ _ _ _ h2, next_of_edge _ _ _ _ h3]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨h0,g1⟩,⟨h1,g2⟩⟩,⟨h2,g3⟩⟩,⟨h3,g4⟩⟩
  exact checked_all k ⟨y,by omega⟩
    ⟨c0,by omega⟩ ⟨c1,by omega⟩ ⟨c2,by omega⟩ ⟨c3,by omega⟩ ht

theorem second_domain_four_edges (k : Fin 3) (y : Nat) (hy : y≤18)
    (p1 p2 p3 p4 : List Nat) (c0 c1 c2 c3 : Nat)
    (h0 : partialEdgeB (53+80*k.val) [12,y] p1 c0=true)
    (h1 : partialEdgeB (54+80*k.val) p1 p2 c1=true)
    (h2 : partialEdgeB (55+80*k.val) p2 p3 c2=true)
    (h3 : partialEdgeB (56+80*k.val) p3 p4 c3=true)
    (g1 : p1.getD 0 0∈headDomain (54+80*k.val))
    (g2 : p2.getD 0 0∈headDomain (55+80*k.val))
    (g3 : p3.getD 0 0∈headDomain (56+80*k.val))
    (g4 : p4.getD 0 0∈headDomain (57+80*k.val)) : y=10 ∨ y=14 := by
  have ht := trace_domain_four_edges k y hy p1 p2 p3 p4 c0 c1 c2 c3
    h0 h1 h2 h3 g1 g2 g3 g4
  rcases ht.2 with ⟨hy10,_⟩ | ⟨hy14,_⟩
  · exact Or.inl hy10
  · exact Or.inr hy14


private theorem middle_checked : ∀ k : Fin 3, ∀ a : Fin 2,
    prefixNext (54+80*k.val)
      (prefixNext (53+80*k.val) [12,10] 0) a.val=[7,6] ∧
    prefixNext (54+80*k.val)
      (prefixNext (53+80*k.val) [12,14] 1) a.val=[7,6] ∧
    prefixNext (55+80*k.val) [7,6] 0=[14,12] := by
  decide +kernel

theorem middle_prefixes_four_edges (k : Fin 3) (y : Nat) (hy : y≤18)
    (p1 p2 p3 p4 : List Nat) (c0 c1 c2 c3 : Nat)
    (h0 : partialEdgeB (53+80*k.val) [12,y] p1 c0=true)
    (h1 : partialEdgeB (54+80*k.val) p1 p2 c1=true)
    (h2 : partialEdgeB (55+80*k.val) p2 p3 c2=true)
    (h3 : partialEdgeB (56+80*k.val) p3 p4 c3=true)
    (g1 : p1.getD 0 0∈headDomain (54+80*k.val))
    (g2 : p2.getD 0 0∈headDomain (55+80*k.val))
    (g3 : p3.getD 0 0∈headDomain (56+80*k.val))
    (g4 : p4.getD 0 0∈headDomain (57+80*k.val)) : p2=[7,6] ∧ p3=[14,12] := by
  have ht := trace_domain_four_edges k y hy p1 p2 p3 p4 c0 c1 c2 c3
    h0 h1 h2 h3 g1 g2 g3 g4
  have bc1 := carry_bound _ _ _ _ h1
  have hm := middle_checked k ⟨c1,by omega⟩
  have e0 := next_of_edge _ _ _ _ h0
  have e1 := next_of_edge _ _ _ _ h1
  rw [←e0] at e1
  have hp2 : p2=[7,6] := by
    rcases ht.2 with ⟨hy10,hc0⟩ | ⟨hy14,hc0⟩
    · rw [hy10,hc0] at e1
      exact e1.symm.trans hm.1
    · rw [hy14,hc0] at e1
      exact e1.symm.trans hm.2.1
  have e2 := next_of_edge _ _ _ _ h2
  rw [hp2,ht.1] at e2
  exact ⟨hp2,e2.symm.trans hm.2.2⟩

/-- Both possible seconds survive this four-edge relaxation.
The phase54 and56 inlets remain independently free in this relaxation.
This makes no assertion that either relaxed trace extends to a cap. -/
theorem two_relaxed_witnesses (k : Fin 3) (a b : Fin 2) :
    fourPrefixB (80*k.val) 10 0 a.val 0 b.val=true ∧
    fourPrefixB (80*k.val) 14 1 a.val 0 b.val=true := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl <;> revert a b <;> decide +kernel

#print axioms trace_domain_four_edges
#print axioms second_domain_four_edges
#print axioms middle_prefixes_four_edges
#print axioms two_relaxed_witnesses
end W20ScalarT240.OuterSecond53
