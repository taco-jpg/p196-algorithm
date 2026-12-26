import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindow45Phase45Head4
import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindow45Phase45Head9
import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindow45Phase46
import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindow45Phase47
import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindow45Phase48

namespace W20ScalarT240.PrefixWindow45
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

private theorem edge_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (h : partialEdgeB t Q Z c = true) :
    (∀ x ∈ Q, x ≤ 18) ∧ c ≤ 1 := by
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, hb⟩, _⟩, hc⟩, _⟩, _⟩
  refine ⟨?_, hc⟩
  intro x hx
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp hb x hx

private theorem edge_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (h : partialEdgeB t Q Z c = true) : observedNext t Q c = Z := by
  have hh := h
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hout := hh.2
  unfold observedNext
  by_cases ha : advance t = 1
  · simp only [if_pos ha, Bool.and_eq_true, decide_eq_true_eq] at hout ⊢
    exact hout.2
  · simp only [if_neg ha, decide_eq_true_eq] at hout ⊢
    exact hout

private theorem checked49_10 :
    ∀ a b : Fin 19, ∀ c : Fin 2,
      partialEdgeB 49 [10,a.val,b.val] (observedNext 49 [10,a.val,b.val] c.val) c.val = true →
      observedNext 49 [10,a.val,b.val] c.val ∈ domain50 →
      [10,a.val,b.val] ∈ domain49 := by decide +kernel

private theorem checked50_0 :
    ∀ a b : Fin 19, ∀ c : Fin 2,
      partialEdgeB 50 [0,a.val,b.val] (observedNext 50 [0,a.val,b.val] c.val) c.val = true →
      observedNext 50 [0,a.val,b.val] c.val ∈ domain51 →
      [0,a.val,b.val] ∈ domain50 := by decide +kernel

private theorem checked51_6 :
    ∀ a b : Fin 19, ∀ c : Fin 2,
      partialEdgeB 51 [6,a.val,b.val] (observedNext 51 [6,a.val,b.val] c.val) c.val = true →
      observedNext 51 [6,a.val,b.val] c.val ∈ domain52 →
      [6,a.val,b.val] ∈ domain51 := by decide +kernel

private theorem checked52_13 :
    ∀ a b : Fin 19, ∀ c : Fin 2,
      partialEdgeB 52 [13,a.val,b.val] (observedNext 52 [13,a.val,b.val] c.val) c.val = true →
      observedNext 52 [13,a.val,b.val] c.val ∈ domain53 →
      [13,a.val,b.val] ∈ domain52 := by decide +kernel

/-- Necessary predecessor domain at the original phase45. -/
theorem backward45 (head a b d c : Nat) (Z : List Nat)
    (hhead : head ∈ [4,9])
    (h : partialEdgeB 45 [head,a,b,d] Z c = true) (hZ : Z ∈ domain46) :
    [head,a,b,d] ∈ domain45 := by
  have hbounds := edge_bounds 45 [head,a,b,d] Z c h
  have ha : a ≤ 18 := hbounds.1 a (by simp)
  have hb : b ≤ 18 := hbounds.1 b (by simp)
  have hd : d ≤ 18 := hbounds.1 d (by simp)
  have ho := edge_output 45 [head,a,b,d] Z c h
  have hc : partialEdgeB 45 [head,a,b,d] (observedNext 45 [head,a,b,d] c) c = true := by
    rw [ho]
    exact h
  have hn : observedNext 45 [head,a,b,d] c ∈ domain46 := by
    rw [ho]
    exact hZ
  have hh : head = 4 ∨ head = 9 := by simpa using hhead
  rcases hh with rfl | rfl
  · exact checked45_4 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨d, by omega⟩ ⟨c, by have := hbounds.2; omega⟩ hc hn
  · exact checked45_9 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨d, by omega⟩ ⟨c, by have := hbounds.2; omega⟩ hc hn

/-- Necessary predecessor domain at the original phase46. -/
theorem backward46 (a b d c : Nat) (Z : List Nat)
    (h : partialEdgeB 46 [9,a,b,d] Z c = true) (hZ : Z ∈ domain47) :
    [9,a,b,d] ∈ domain46 := by
  have hbounds := edge_bounds 46 [9,a,b,d] Z c h
  have ha : a ≤ 18 := hbounds.1 a (by simp)
  have hb : b ≤ 18 := hbounds.1 b (by simp)
  have hd : d ≤ 18 := hbounds.1 d (by simp)
  have ho := edge_output 46 [9,a,b,d] Z c h
  have hc : partialEdgeB 46 [9,a,b,d] (observedNext 46 [9,a,b,d] c) c = true := by
    rw [ho]
    exact h
  have hn : observedNext 46 [9,a,b,d] c ∈ domain47 := by
    rw [ho]
    exact hZ
  exact checked46_9 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨d, by omega⟩ ⟨c, by have := hbounds.2; omega⟩ hc hn

/-- Necessary predecessor domain at the original phase47. -/
theorem backward47 (a b d c : Nat) (Z : List Nat)
    (h : partialEdgeB 47 [13,a,b,d] Z c = true) (hZ : Z ∈ domain48) :
    [13,a,b,d] ∈ domain47 := by
  have hbounds := edge_bounds 47 [13,a,b,d] Z c h
  have ha : a ≤ 18 := hbounds.1 a (by simp)
  have hb : b ≤ 18 := hbounds.1 b (by simp)
  have hd : d ≤ 18 := hbounds.1 d (by simp)
  have ho := edge_output 47 [13,a,b,d] Z c h
  have hc : partialEdgeB 47 [13,a,b,d] (observedNext 47 [13,a,b,d] c) c = true := by
    rw [ho]
    exact h
  have hn : observedNext 47 [13,a,b,d] c ∈ domain48 := by
    rw [ho]
    exact hZ
  exact checked47_13 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨d, by omega⟩ ⟨c, by have := hbounds.2; omega⟩ hc hn

/-- Necessary predecessor domain at the original phase48. -/
theorem backward48 (a b d c : Nat) (Z : List Nat)
    (h : partialEdgeB 48 [7,a,b,d] Z c = true) (hZ : Z ∈ domain49) :
    [7,a,b,d] ∈ domain48 := by
  have hbounds := edge_bounds 48 [7,a,b,d] Z c h
  have ha : a ≤ 18 := hbounds.1 a (by simp)
  have hb : b ≤ 18 := hbounds.1 b (by simp)
  have hd : d ≤ 18 := hbounds.1 d (by simp)
  have ho := edge_output 48 [7,a,b,d] Z c h
  have hc : partialEdgeB 48 [7,a,b,d] (observedNext 48 [7,a,b,d] c) c = true := by
    rw [ho]
    exact h
  have hn : observedNext 48 [7,a,b,d] c ∈ domain49 := by
    rw [ho]
    exact hZ
  exact checked48_7 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨d, by omega⟩ ⟨c, by have := hbounds.2; omega⟩ hc hn

/-- Necessary predecessor domain at the original phase49. -/
theorem backward49 (a b c : Nat) (Z : List Nat)
    (h : partialEdgeB 49 [10,a,b] Z c = true) (hZ : Z ∈ domain50) :
    [10,a,b] ∈ domain49 := by
  have hbounds := edge_bounds 49 [10,a,b] Z c h
  have ha : a ≤ 18 := hbounds.1 a (by simp)
  have hb : b ≤ 18 := hbounds.1 b (by simp)
  have ho := edge_output 49 [10,a,b] Z c h
  have hc : partialEdgeB 49 [10,a,b] (observedNext 49 [10,a,b] c) c = true := by
    rw [ho]
    exact h
  have hn : observedNext 49 [10,a,b] c ∈ domain50 := by
    rw [ho]
    exact hZ
  exact checked49_10 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by have := hbounds.2; omega⟩ hc hn

/-- Necessary predecessor domain at the original phase50. -/
theorem backward50 (a b c : Nat) (Z : List Nat)
    (h : partialEdgeB 50 [0,a,b] Z c = true) (hZ : Z ∈ domain51) :
    [0,a,b] ∈ domain50 := by
  have hbounds := edge_bounds 50 [0,a,b] Z c h
  have ha : a ≤ 18 := hbounds.1 a (by simp)
  have hb : b ≤ 18 := hbounds.1 b (by simp)
  have ho := edge_output 50 [0,a,b] Z c h
  have hc : partialEdgeB 50 [0,a,b] (observedNext 50 [0,a,b] c) c = true := by
    rw [ho]
    exact h
  have hn : observedNext 50 [0,a,b] c ∈ domain51 := by
    rw [ho]
    exact hZ
  exact checked50_0 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by have := hbounds.2; omega⟩ hc hn

/-- Necessary predecessor domain at the original phase51. -/
theorem backward51 (a b c : Nat) (Z : List Nat)
    (h : partialEdgeB 51 [6,a,b] Z c = true) (hZ : Z ∈ domain52) :
    [6,a,b] ∈ domain51 := by
  have hbounds := edge_bounds 51 [6,a,b] Z c h
  have ha : a ≤ 18 := hbounds.1 a (by simp)
  have hb : b ≤ 18 := hbounds.1 b (by simp)
  have ho := edge_output 51 [6,a,b] Z c h
  have hc : partialEdgeB 51 [6,a,b] (observedNext 51 [6,a,b] c) c = true := by
    rw [ho]
    exact h
  have hn : observedNext 51 [6,a,b] c ∈ domain52 := by
    rw [ho]
    exact hZ
  exact checked51_6 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by have := hbounds.2; omega⟩ hc hn

/-- Necessary predecessor domain at the original phase52. -/
theorem backward52 (a b c : Nat) (Z : List Nat)
    (h : partialEdgeB 52 [13,a,b] Z c = true) (hZ : Z ∈ domain53) :
    [13,a,b] ∈ domain52 := by
  have hbounds := edge_bounds 52 [13,a,b] Z c h
  have ha : a ≤ 18 := hbounds.1 a (by simp)
  have hb : b ≤ 18 := hbounds.1 b (by simp)
  have ho := edge_output 52 [13,a,b] Z c h
  have hc : partialEdgeB 52 [13,a,b] (observedNext 52 [13,a,b] c) c = true := by
    rw [ho]
    exact h
  have hn : observedNext 52 [13,a,b] c ∈ domain53 := by
    rw [ho]
    exact hZ
  exact checked52_13 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by have := hbounds.2; omega⟩ hc hn

private theorem terminal53_checked :
    ∀ z : Fin 19, [12,z.val] ∈ domain53 := by decide +kernel

/-- Every bounded actual terminal second coefficient is retained. -/
theorem terminal53 (z : Nat) (hz : z ≤ 18) : [12,z] ∈ domain53 :=
  terminal53_checked ⟨z, by omega⟩

private theorem triples45_checked :
    domain45.all (fun Q => decide (Q.take 3 ∈ triples45)) = true := by decide +kernel

/-- The exact predecessor domain has only these21 possible leading triples. -/
theorem initial_triple (Q : List Nat) (hQ : Q ∈ domain45) : Q.take 3 ∈ triples45 :=
  of_decide_eq_true (List.all_eq_true.mp triples45_checked Q hQ)

#print axioms backward45
#print axioms backward46
#print axioms backward47
#print axioms backward48
#print axioms backward49
#print axioms backward50
#print axioms backward51
#print axioms backward52
#print axioms terminal53
#print axioms initial_triple
end W20ScalarT240.PrefixWindow45
