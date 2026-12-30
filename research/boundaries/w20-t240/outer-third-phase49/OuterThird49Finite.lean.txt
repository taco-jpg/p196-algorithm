import P196.W20ScalarT240.OuterThird51Finite

/-! Eight original prefix edges obstruct [10,6,2,w,v] at49,129,209. -/
namespace W20ScalarT240.OuterThird49
open ExceptionalPrefix
open OuterThird51 (prefixNext)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def prefixChainB : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n+1, t, src =>
    ([0,1] : List Nat).any fun c =>
      let dst := prefixNext t src c
      (partialEdgeB t src dst c &&
        decide (dst.getD 0 0 ∈ headDomain (t+1))) &&
      prefixChainB n (t+1) dst

private theorem checked49 : ∀ w v : Fin 19,
    prefixChainB 8 49 [10,6,2,w.val,v.val] = false := by
  decide +kernel

private theorem checked129 : ∀ w v : Fin 19,
    prefixChainB 8 129 [10,6,2,w.val,v.val] = false := by
  decide +kernel

private theorem checked209 : ∀ w v : Fin 19,
    prefixChainB 8 209 [10,6,2,w.val,v.val] = false := by
  decide +kernel

private theorem checked_all (k : Fin 3) (w v : Fin 19) :
    prefixChainB 8 (49+80*k.val) [10,6,2,w.val,v.val] = false := by
  rcases k with ⟨k,hk⟩
  have hcases : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact checked49 w v
  · exact checked129 w v
  · exact checked209 w v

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

theorem no_third_two_eight_edges (k : Fin 3) (w v : Nat)
    (hw : w≤18) (hv : v≤18)
    (p1 p2 p3 p4 p5 p6 p7 p8 : List Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (h0 : partialEdgeB (49+80*k.val) [10,6,2,w,v] p1 c0=true)
    (h1 : partialEdgeB (50+80*k.val) p1 p2 c1=true)
    (h2 : partialEdgeB (51+80*k.val) p2 p3 c2=true)
    (h3 : partialEdgeB (52+80*k.val) p3 p4 c3=true)
    (h4 : partialEdgeB (53+80*k.val) p4 p5 c4=true)
    (h5 : partialEdgeB (54+80*k.val) p5 p6 c5=true)
    (h6 : partialEdgeB (55+80*k.val) p6 p7 c6=true)
    (h7 : partialEdgeB (56+80*k.val) p7 p8 c7=true)
    (g1 : p1.getD 0 0 ∈ headDomain (50+80*k.val))
    (g2 : p2.getD 0 0 ∈ headDomain (51+80*k.val))
    (g3 : p3.getD 0 0 ∈ headDomain (52+80*k.val))
    (g4 : p4.getD 0 0 ∈ headDomain (53+80*k.val))
    (g5 : p5.getD 0 0 ∈ headDomain (54+80*k.val))
    (g6 : p6.getD 0 0 ∈ headDomain (55+80*k.val))
    (g7 : p7.getD 0 0 ∈ headDomain (56+80*k.val))
    (g8 : p8.getD 0 0 ∈ headDomain (57+80*k.val)) : False := by
  have s7 := chain_step_at 0 56 (80*k.val) c7 p7 p8 h7 g8 rfl
  have s6 := chain_step_at 1 55 (80*k.val) c6 p6 p7 h6 g7 s7
  have s5 := chain_step_at 2 54 (80*k.val) c5 p5 p6 h5 g6 s6
  have s4 := chain_step_at 3 53 (80*k.val) c4 p4 p5 h4 g5 s5
  have s3 := chain_step_at 4 52 (80*k.val) c3 p3 p4 h3 g4 s4
  have s2 := chain_step_at 5 51 (80*k.val) c2 p2 p3 h2 g3 s3
  have s1 := chain_step_at 6 50 (80*k.val) c1 p1 p2 h1 g2 s2
  have s0 := chain_step_at 7 49 (80*k.val) c0 [10,6,2,w,v] p1 h0 g1 s1
  have hf := checked_all k ⟨w,by omega⟩ ⟨v,by omega⟩
  change prefixChainB 8 (49+80*k.val) [10,6,2,w,v]=false at hf
  rw [s0] at hf
  cases hf

#print axioms no_third_two_eight_edges
end W20ScalarT240.OuterThird49
