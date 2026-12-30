import P196.Boundaries.Scalar240.OuterColumns.HeadDomains
import P196.Boundaries.Scalar240.OuterColumns.ExceptionalPrefix

/-! Five original observed-prefix edges obstruct outer third coefficient9
at51,131,211. The original partialEdgeB and all five known heads remain. -/
namespace W20ScalarT240.OuterThird51
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def prefixNext (t : Nat) (src : List Nat) (c : Nat) : List Nat :=
  if advance t=1 then (partialRaw t src c).drop 1 else partialRaw t src c

def fivePrefixB (b y c0 c1 c2 c3 c4 : Nat) : Bool :=
  let p0 := [6,y,9]
  let p1 := prefixNext (51+b) p0 c0
  let p2 := prefixNext (52+b) p1 c1
  let p3 := prefixNext (53+b) p2 c2
  let p4 := prefixNext (54+b) p3 c3
  let p5 := prefixNext (55+b) p4 c4
  (partialEdgeB (51+b) p0 p1 c0 &&
    decide (p1.getD 0 0∈headDomain (52+b))) &&
  (partialEdgeB (52+b) p1 p2 c1 &&
    decide (p2.getD 0 0∈headDomain (53+b))) &&
  (partialEdgeB (53+b) p2 p3 c2 &&
    decide (p3.getD 0 0∈headDomain (54+b))) &&
  (partialEdgeB (54+b) p3 p4 c3 &&
    decide (p4.getD 0 0∈headDomain (55+b))) &&
  (partialEdgeB (55+b) p4 p5 c4 &&
    decide (p5.getD 0 0∈headDomain (56+b)))

private theorem checked51 : ∀ y : Fin 19, ∀ c0 c1 c2 c3 c4 : Fin 2,
    fivePrefixB 0 y.val c0.val c1.val c2.val c3.val c4.val=false := by
  decide +kernel
private theorem checked131 : ∀ y : Fin 19, ∀ c0 c1 c2 c3 c4 : Fin 2,
    fivePrefixB 80 y.val c0.val c1.val c2.val c3.val c4.val=false := by
  decide +kernel
private theorem checked211 : ∀ y : Fin 19, ∀ c0 c1 c2 c3 c4 : Fin 2,
    fivePrefixB 160 y.val c0.val c1.val c2.val c3.val c4.val=false := by
  decide +kernel

private theorem checked_all (k : Fin 3) (y : Fin 19)
    (c0 c1 c2 c3 c4 : Fin 2) :
    fivePrefixB (80*k.val) y.val c0.val c1.val c2.val c3.val c4.val=false := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact checked51 y c0 c1 c2 c3 c4
  · exact checked131 y c0 c1 c2 c3 c4
  · exact checked211 y c0 c1 c2 c3 c4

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

theorem no_third_nine_five_edges (k : Fin 3) (y : Nat) (hy : y≤18)
    (p1 p2 p3 p4 p5 : List Nat) (c0 c1 c2 c3 c4 : Nat)
    (h0 : partialEdgeB (51+80*k.val) [6,y,9] p1 c0=true)
    (h1 : partialEdgeB (52+80*k.val) p1 p2 c1=true)
    (h2 : partialEdgeB (53+80*k.val) p2 p3 c2=true)
    (h3 : partialEdgeB (54+80*k.val) p3 p4 c3=true)
    (h4 : partialEdgeB (55+80*k.val) p4 p5 c4=true)
    (g1 : p1.getD 0 0∈headDomain (52+80*k.val))
    (g2 : p2.getD 0 0∈headDomain (53+80*k.val))
    (g3 : p3.getD 0 0∈headDomain (54+80*k.val))
    (g4 : p4.getD 0 0∈headDomain (55+80*k.val))
    (g5 : p5.getD 0 0∈headDomain (56+80*k.val)) : False := by
  have b0 := carry_bound _ _ _ _ h0
  have b1 := carry_bound _ _ _ _ h1
  have b2 := carry_bound _ _ _ _ h2
  have b3 := carry_bound _ _ _ _ h3
  have b4 := carry_bound _ _ _ _ h4
  have ht : fivePrefixB (80*k.val) y c0 c1 c2 c3 c4=true := by
    dsimp only [fivePrefixB]
    rw [next_of_edge _ _ _ _ h0, next_of_edge _ _ _ _ h1,
      next_of_edge _ _ _ _ h2, next_of_edge _ _ _ _ h3,
      next_of_edge _ _ _ _ h4]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨h0,g1⟩,⟨h1,g2⟩⟩,⟨h2,g3⟩⟩,⟨h3,g4⟩⟩,⟨h4,g5⟩⟩
  have hf := checked_all k ⟨y,by omega⟩
    ⟨c0,by omega⟩ ⟨c1,by omega⟩ ⟨c2,by omega⟩
    ⟨c3,by omega⟩ ⟨c4,by omega⟩
  change fivePrefixB (80*k.val) y c0 c1 c2 c3 c4=false at hf
  rw [ht] at hf
  cases hf

#print axioms no_third_nine_five_edges
end W20ScalarT240.OuterThird51
