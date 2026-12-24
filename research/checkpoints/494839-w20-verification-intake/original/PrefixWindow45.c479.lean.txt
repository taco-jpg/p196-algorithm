import P196.W20ScalarT240.ExceptionalPrefix

/-!
Backwards domains for the original phases45..53 with four observed cells
through48, three through52, and two at53. Every finite check uses the exact
partialEdgeB predicate. Source and target are the same shared prefixes in
adjacent steps; deeper inlets remain independent actual-time bits. The
physical capsB composition must separately supply the established head facts.
-/
namespace W20ScalarT240.PrefixWindow45
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def domain45 : List (List Nat) := [[4,5,9,10],[4,5,9,11],[4,5,9,12],[4,5,9,13],[4,5,10,4],[4,5,10,9],[4,5,12,0],[4,5,12,4],[4,5,12,5],[4,5,12,9],[4,5,12,10],[4,5,12,14],[4,5,14,9],[4,5,14,10],[4,5,14,12],[4,5,16,9],[4,5,16,10],[4,5,16,14],[4,5,16,15],[4,5,17,0],[4,5,17,4],[4,5,17,9],[4,7,12,1],[4,7,12,2],[4,7,12,6],[4,7,12,12],[4,7,12,14],[4,7,12,16],[4,7,12,17],[4,7,12,18],[4,7,13,1],[4,7,13,2],[4,7,13,3],[4,7,13,4],[4,7,13,5],[4,7,13,6],[4,7,13,8],[4,7,13,9],[4,7,14,4],[4,7,14,9],[4,7,16,9],[4,7,16,11],[4,7,16,12],[4,7,16,14],[4,7,16,16],[4,7,17,2],[4,7,17,6],[4,7,17,7],[4,7,17,8],[4,7,17,11],[4,7,17,12],[4,7,17,13],[4,7,17,15],[4,7,17,16],[4,7,17,18],[9,5,0,4],[9,5,2,0],[9,5,2,1],[9,5,2,5],[9,5,2,10],[9,5,2,15],[9,5,4,10],[9,5,4,11],[9,5,4,12],[9,5,4,13],[9,5,6,9],[9,5,6,10],[9,5,6,11],[9,5,6,14],[9,5,6,15],[9,5,7,0],[9,5,7,4],[9,5,7,5],[9,7,2,0],[9,7,2,2],[9,7,2,6],[9,7,2,7],[9,7,2,9],[9,7,2,12],[9,7,2,13],[9,7,2,14],[9,7,2,17],[9,7,3,1],[9,7,3,2],[9,7,3,4],[9,7,3,6],[9,7,3,7],[9,7,3,8],[9,7,3,9],[9,7,4,4],[9,7,6,9],[9,7,6,10],[9,7,6,12],[9,7,6,14],[9,7,6,16],[9,7,6,17],[9,7,7,2],[9,7,7,3],[9,7,7,7],[9,7,7,9],[9,7,7,11],[9,7,7,12],[9,7,7,14],[9,7,7,16],[9,7,7,17],[9,7,7,18]]

def domain46 : List (List Nat) := [[9,11,0,9],[9,11,4,0],[9,11,4,1],[9,11,4,2],[9,11,4,10],[9,11,4,11],[9,11,5,0],[9,11,5,1],[9,11,5,10],[9,11,9,0],[9,11,9,1],[9,11,9,2],[9,11,9,5],[9,11,9,6],[9,11,13,0],[9,11,13,1],[9,11,13,2],[9,11,13,9],[9,11,13,10],[9,11,13,11],[9,11,14,0],[9,11,14,1],[9,11,14,9],[9,11,14,10],[9,15,4,0],[9,15,4,4],[9,15,4,5],[9,15,4,13],[9,15,4,14],[9,15,5,5],[9,15,5,6],[9,15,5,9],[9,15,5,14],[9,15,5,15],[9,15,5,18],[9,15,6,3],[9,15,6,4],[9,15,6,5],[9,15,6,8],[9,15,6,9],[9,15,6,12],[9,15,6,13],[9,15,6,14],[9,15,6,17],[9,15,6,18],[9,15,8,9],[9,15,13,0],[9,15,13,4],[9,15,13,5],[9,15,13,9],[9,15,13,13],[9,15,13,14],[9,15,14,5],[9,15,14,6],[9,15,14,14],[9,15,14,15],[9,15,14,18],[9,15,15,3],[9,15,15,4],[9,15,15,5],[9,15,15,8],[9,15,15,12],[9,15,15,13],[9,15,15,14],[9,15,15,17],[9,15,15,18]]

def domain47 : List (List Nat) := [[13,1,0,4],[13,1,0,9],[13,1,1,10],[13,1,1,11],[13,1,1,12],[13,1,1,15],[13,1,1,16],[13,1,2,10],[13,1,2,11],[13,1,2,12],[13,1,2,15],[13,1,2,16],[13,1,6,0],[13,1,6,1],[13,1,6,2],[13,1,6,4],[13,1,6,5],[13,1,6,6],[13,1,7,0],[13,1,7,1],[13,1,7,2],[13,1,7,4],[13,1,7,5],[13,1,7,6],[13,5,10,4],[13,5,10,8],[13,5,10,9],[13,5,11,10],[13,5,11,11],[13,5,11,14],[13,5,11,15],[13,5,11,16],[13,5,12,9],[13,5,12,10],[13,5,12,11],[13,5,12,14],[13,5,12,15],[13,5,12,16],[13,5,14,18],[13,5,16,0],[13,5,16,1],[13,5,16,4],[13,5,16,5],[13,5,16,6],[13,5,16,9],[13,5,17,0],[13,5,17,1],[13,5,17,4],[13,5,17,5],[13,5,17,6],[13,5,17,9]]

def domain48 : List (List Nat) := [[7,3,0,9],[7,3,0,18],[7,3,3,1],[7,3,3,2],[7,3,3,3],[7,3,3,4],[7,3,3,10],[7,3,3,11],[7,3,3,12],[7,3,3,13],[7,3,5,0],[7,3,5,1],[7,3,5,2],[7,3,5,3],[7,3,5,4],[7,3,5,10],[7,3,5,11],[7,3,5,12],[7,3,5,13],[7,3,12,1],[7,3,12,2],[7,3,12,3],[7,3,12,4],[7,3,12,9],[7,3,12,10],[7,3,12,11],[7,3,12,12],[7,3,12,13],[7,3,14,0],[7,3,14,1],[7,3,14,2],[7,3,14,3],[7,3,14,4],[7,3,14,9],[7,3,14,10],[7,3,14,11],[7,3,14,12],[7,3,14,13],[7,12,0,9],[7,12,0,18],[7,12,3,1],[7,12,3,2],[7,12,3,3],[7,12,3,4],[7,12,3,10],[7,12,3,11],[7,12,3,12],[7,12,3,13],[7,12,5,0],[7,12,5,1],[7,12,5,2],[7,12,5,3],[7,12,5,4],[7,12,5,10],[7,12,5,11],[7,12,5,12],[7,12,5,13],[7,12,9,18],[7,12,12,1],[7,12,12,2],[7,12,12,3],[7,12,12,4],[7,12,12,9],[7,12,12,10],[7,12,12,11],[7,12,12,12],[7,12,12,13],[7,12,14,0],[7,12,14,1],[7,12,14,2],[7,12,14,3],[7,12,14,4],[7,12,14,9],[7,12,14,10],[7,12,14,11],[7,12,14,12],[7,12,14,13]]

def domain49 : List (List Nat) := [[10,1,10],[10,1,11],[10,1,12],[10,1,15],[10,1,16],[10,1,17],[10,3,9],[10,3,10],[10,3,11],[10,3,12],[10,3,13],[10,3,14],[10,3,15],[10,3,16],[10,3,17],[10,3,18],[10,6,0],[10,6,1],[10,6,2],[10,6,4],[10,6,5],[10,6,6],[10,6,7],[10,8,0],[10,8,1],[10,8,2],[10,8,3],[10,8,4],[10,8,5],[10,8,6],[10,8,7],[10,8,8],[10,8,9]]

def domain50 : List (List Nat) := [[0,4,0],[0,4,1],[0,4,2],[0,4,3],[0,4,4],[0,4,5],[0,4,10],[0,4,11],[0,4,12],[0,4,13],[0,4,14],[0,8,1],[0,8,2],[0,8,3],[0,8,4],[0,8,5],[0,8,6],[0,8,7],[0,8,8],[0,8,9],[0,8,10],[0,8,11],[0,8,12],[0,8,13],[0,8,14],[0,8,15],[0,8,16],[0,8,17],[0,8,18],[0,13,0],[0,13,1],[0,13,2],[0,13,3],[0,13,4],[0,13,5],[0,13,9],[0,13,10],[0,13,11],[0,13,12],[0,13,13],[0,13,14],[0,17,1],[0,17,2],[0,17,3],[0,17,4],[0,17,5],[0,17,6],[0,17,7],[0,17,8],[0,17,10],[0,17,11],[0,17,12],[0,17,13],[0,17,14],[0,17,15],[0,17,16],[0,17,17],[0,17,18]]

def domain51 : List (List Nat) := [[6,4,0],[6,4,1],[6,4,2],[6,4,3],[6,4,4],[6,4,5],[6,4,6],[6,4,7],[6,4,8],[6,4,9],[6,8,9],[6,8,10],[6,8,11],[6,8,12],[6,8,13],[6,8,14],[6,8,15],[6,8,16],[6,8,17],[6,8,18]]

def domain52 : List (List Nat) := [[13,8,0],[13,8,1],[13,8,2],[13,8,3],[13,8,4],[13,8,5],[13,8,6],[13,8,7],[13,8,8],[13,8,9],[13,8,10],[13,8,11],[13,8,12],[13,8,13],[13,8,14],[13,8,15],[13,8,16],[13,8,17],[13,8,18],[13,17,0],[13,17,1],[13,17,2],[13,17,3],[13,17,4],[13,17,5],[13,17,6],[13,17,7],[13,17,8],[13,17,9],[13,17,10],[13,17,11],[13,17,12],[13,17,13],[13,17,14],[13,17,15],[13,17,16],[13,17,17],[13,17,18]]

def domain53 : List (List Nat) := [[12,0],[12,1],[12,2],[12,3],[12,4],[12,5],[12,6],[12,7],[12,8],[12,9],[12,10],[12,11],[12,12],[12,13],[12,14],[12,15],[12,16],[12,17],[12,18]]

def triples45 : List (List Nat) := [[4,5,9],[4,5,10],[4,5,12],[4,5,14],[4,5,16],[4,5,17],[4,7,12],[4,7,13],[4,7,14],[4,7,16],[4,7,17],[9,5,0],[9,5,2],[9,5,4],[9,5,6],[9,5,7],[9,7,2],[9,7,3],[9,7,4],[9,7,6],[9,7,7]]

def observedNext (t : Nat) (Q : List Nat) (c : Nat) : List Nat :=
  if advance t = 1 then (partialRaw t Q c).drop 1 else partialRaw t Q c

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

private theorem checked45_4_a00 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,0,b.val,d.val] (observedNext 45 [4,0,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,0,b.val,d.val] c.val ∈ domain46 →
      [4,0,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a01 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,1,b.val,d.val] (observedNext 45 [4,1,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,1,b.val,d.val] c.val ∈ domain46 →
      [4,1,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a02 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,2,b.val,d.val] (observedNext 45 [4,2,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,2,b.val,d.val] c.val ∈ domain46 →
      [4,2,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a03 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,3,b.val,d.val] (observedNext 45 [4,3,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,3,b.val,d.val] c.val ∈ domain46 →
      [4,3,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a04 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,4,b.val,d.val] (observedNext 45 [4,4,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,4,b.val,d.val] c.val ∈ domain46 →
      [4,4,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a05 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,5,b.val,d.val] (observedNext 45 [4,5,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,5,b.val,d.val] c.val ∈ domain46 →
      [4,5,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a06 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,6,b.val,d.val] (observedNext 45 [4,6,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,6,b.val,d.val] c.val ∈ domain46 →
      [4,6,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a07 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,7,b.val,d.val] (observedNext 45 [4,7,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,7,b.val,d.val] c.val ∈ domain46 →
      [4,7,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a08 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,8,b.val,d.val] (observedNext 45 [4,8,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,8,b.val,d.val] c.val ∈ domain46 →
      [4,8,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a09 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,9,b.val,d.val] (observedNext 45 [4,9,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,9,b.val,d.val] c.val ∈ domain46 →
      [4,9,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a10 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,10,b.val,d.val] (observedNext 45 [4,10,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,10,b.val,d.val] c.val ∈ domain46 →
      [4,10,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a11 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,11,b.val,d.val] (observedNext 45 [4,11,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,11,b.val,d.val] c.val ∈ domain46 →
      [4,11,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a12 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,12,b.val,d.val] (observedNext 45 [4,12,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,12,b.val,d.val] c.val ∈ domain46 →
      [4,12,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a13 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,13,b.val,d.val] (observedNext 45 [4,13,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,13,b.val,d.val] c.val ∈ domain46 →
      [4,13,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a14 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,14,b.val,d.val] (observedNext 45 [4,14,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,14,b.val,d.val] c.val ∈ domain46 →
      [4,14,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a15 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,15,b.val,d.val] (observedNext 45 [4,15,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,15,b.val,d.val] c.val ∈ domain46 →
      [4,15,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a16 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,16,b.val,d.val] (observedNext 45 [4,16,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,16,b.val,d.val] c.val ∈ domain46 →
      [4,16,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a17 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,17,b.val,d.val] (observedNext 45 [4,17,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,17,b.val,d.val] c.val ∈ domain46 →
      [4,17,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4_a18 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,18,b.val,d.val] (observedNext 45 [4,18,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,18,b.val,d.val] c.val ∈ domain46 →
      [4,18,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_4 :
    ∀ a b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [4,a.val,b.val,d.val] (observedNext 45 [4,a.val,b.val,d.val] c.val) c.val = true →
      observedNext 45 [4,a.val,b.val,d.val] c.val ∈ domain46 →
      [4,a.val,b.val,d.val] ∈ domain45 := by
  refine Fin.cases checked45_4_a00 ?_
  refine Fin.cases checked45_4_a01 ?_
  refine Fin.cases checked45_4_a02 ?_
  refine Fin.cases checked45_4_a03 ?_
  refine Fin.cases checked45_4_a04 ?_
  refine Fin.cases checked45_4_a05 ?_
  refine Fin.cases checked45_4_a06 ?_
  refine Fin.cases checked45_4_a07 ?_
  refine Fin.cases checked45_4_a08 ?_
  refine Fin.cases checked45_4_a09 ?_
  refine Fin.cases checked45_4_a10 ?_
  refine Fin.cases checked45_4_a11 ?_
  refine Fin.cases checked45_4_a12 ?_
  refine Fin.cases checked45_4_a13 ?_
  refine Fin.cases checked45_4_a14 ?_
  refine Fin.cases checked45_4_a15 ?_
  refine Fin.cases checked45_4_a16 ?_
  refine Fin.cases checked45_4_a17 ?_
  refine Fin.cases checked45_4_a18 ?_
  intro a
  exact Fin.elim0 a

private theorem checked45_9_a00 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,0,b.val,d.val] (observedNext 45 [9,0,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,0,b.val,d.val] c.val ∈ domain46 →
      [9,0,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a01 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,1,b.val,d.val] (observedNext 45 [9,1,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,1,b.val,d.val] c.val ∈ domain46 →
      [9,1,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a02 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,2,b.val,d.val] (observedNext 45 [9,2,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,2,b.val,d.val] c.val ∈ domain46 →
      [9,2,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a03 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,3,b.val,d.val] (observedNext 45 [9,3,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,3,b.val,d.val] c.val ∈ domain46 →
      [9,3,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a04 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,4,b.val,d.val] (observedNext 45 [9,4,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,4,b.val,d.val] c.val ∈ domain46 →
      [9,4,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a05 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,5,b.val,d.val] (observedNext 45 [9,5,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,5,b.val,d.val] c.val ∈ domain46 →
      [9,5,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a06 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,6,b.val,d.val] (observedNext 45 [9,6,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,6,b.val,d.val] c.val ∈ domain46 →
      [9,6,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a07 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,7,b.val,d.val] (observedNext 45 [9,7,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,7,b.val,d.val] c.val ∈ domain46 →
      [9,7,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a08 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,8,b.val,d.val] (observedNext 45 [9,8,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,8,b.val,d.val] c.val ∈ domain46 →
      [9,8,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a09 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,9,b.val,d.val] (observedNext 45 [9,9,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,9,b.val,d.val] c.val ∈ domain46 →
      [9,9,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a10 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,10,b.val,d.val] (observedNext 45 [9,10,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,10,b.val,d.val] c.val ∈ domain46 →
      [9,10,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a11 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,11,b.val,d.val] (observedNext 45 [9,11,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,11,b.val,d.val] c.val ∈ domain46 →
      [9,11,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a12 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,12,b.val,d.val] (observedNext 45 [9,12,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,12,b.val,d.val] c.val ∈ domain46 →
      [9,12,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a13 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,13,b.val,d.val] (observedNext 45 [9,13,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,13,b.val,d.val] c.val ∈ domain46 →
      [9,13,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a14 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,14,b.val,d.val] (observedNext 45 [9,14,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,14,b.val,d.val] c.val ∈ domain46 →
      [9,14,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a15 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,15,b.val,d.val] (observedNext 45 [9,15,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,15,b.val,d.val] c.val ∈ domain46 →
      [9,15,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a16 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,16,b.val,d.val] (observedNext 45 [9,16,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,16,b.val,d.val] c.val ∈ domain46 →
      [9,16,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a17 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,17,b.val,d.val] (observedNext 45 [9,17,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,17,b.val,d.val] c.val ∈ domain46 →
      [9,17,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9_a18 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,18,b.val,d.val] (observedNext 45 [9,18,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,18,b.val,d.val] c.val ∈ domain46 →
      [9,18,b.val,d.val] ∈ domain45 := by decide +kernel

private theorem checked45_9 :
    ∀ a b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 45 [9,a.val,b.val,d.val] (observedNext 45 [9,a.val,b.val,d.val] c.val) c.val = true →
      observedNext 45 [9,a.val,b.val,d.val] c.val ∈ domain46 →
      [9,a.val,b.val,d.val] ∈ domain45 := by
  refine Fin.cases checked45_9_a00 ?_
  refine Fin.cases checked45_9_a01 ?_
  refine Fin.cases checked45_9_a02 ?_
  refine Fin.cases checked45_9_a03 ?_
  refine Fin.cases checked45_9_a04 ?_
  refine Fin.cases checked45_9_a05 ?_
  refine Fin.cases checked45_9_a06 ?_
  refine Fin.cases checked45_9_a07 ?_
  refine Fin.cases checked45_9_a08 ?_
  refine Fin.cases checked45_9_a09 ?_
  refine Fin.cases checked45_9_a10 ?_
  refine Fin.cases checked45_9_a11 ?_
  refine Fin.cases checked45_9_a12 ?_
  refine Fin.cases checked45_9_a13 ?_
  refine Fin.cases checked45_9_a14 ?_
  refine Fin.cases checked45_9_a15 ?_
  refine Fin.cases checked45_9_a16 ?_
  refine Fin.cases checked45_9_a17 ?_
  refine Fin.cases checked45_9_a18 ?_
  intro a
  exact Fin.elim0 a

private theorem checked46_9_a00 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,0,b.val,d.val] (observedNext 46 [9,0,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,0,b.val,d.val] c.val ∈ domain47 →
      [9,0,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a01 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,1,b.val,d.val] (observedNext 46 [9,1,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,1,b.val,d.val] c.val ∈ domain47 →
      [9,1,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a02 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,2,b.val,d.val] (observedNext 46 [9,2,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,2,b.val,d.val] c.val ∈ domain47 →
      [9,2,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a03 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,3,b.val,d.val] (observedNext 46 [9,3,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,3,b.val,d.val] c.val ∈ domain47 →
      [9,3,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a04 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,4,b.val,d.val] (observedNext 46 [9,4,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,4,b.val,d.val] c.val ∈ domain47 →
      [9,4,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a05 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,5,b.val,d.val] (observedNext 46 [9,5,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,5,b.val,d.val] c.val ∈ domain47 →
      [9,5,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a06 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,6,b.val,d.val] (observedNext 46 [9,6,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,6,b.val,d.val] c.val ∈ domain47 →
      [9,6,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a07 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,7,b.val,d.val] (observedNext 46 [9,7,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,7,b.val,d.val] c.val ∈ domain47 →
      [9,7,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a08 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,8,b.val,d.val] (observedNext 46 [9,8,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,8,b.val,d.val] c.val ∈ domain47 →
      [9,8,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a09 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,9,b.val,d.val] (observedNext 46 [9,9,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,9,b.val,d.val] c.val ∈ domain47 →
      [9,9,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a10 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,10,b.val,d.val] (observedNext 46 [9,10,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,10,b.val,d.val] c.val ∈ domain47 →
      [9,10,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a11 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,11,b.val,d.val] (observedNext 46 [9,11,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,11,b.val,d.val] c.val ∈ domain47 →
      [9,11,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a12 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,12,b.val,d.val] (observedNext 46 [9,12,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,12,b.val,d.val] c.val ∈ domain47 →
      [9,12,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a13 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,13,b.val,d.val] (observedNext 46 [9,13,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,13,b.val,d.val] c.val ∈ domain47 →
      [9,13,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a14 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,14,b.val,d.val] (observedNext 46 [9,14,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,14,b.val,d.val] c.val ∈ domain47 →
      [9,14,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a15 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,15,b.val,d.val] (observedNext 46 [9,15,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,15,b.val,d.val] c.val ∈ domain47 →
      [9,15,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a16 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,16,b.val,d.val] (observedNext 46 [9,16,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,16,b.val,d.val] c.val ∈ domain47 →
      [9,16,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a17 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,17,b.val,d.val] (observedNext 46 [9,17,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,17,b.val,d.val] c.val ∈ domain47 →
      [9,17,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9_a18 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,18,b.val,d.val] (observedNext 46 [9,18,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,18,b.val,d.val] c.val ∈ domain47 →
      [9,18,b.val,d.val] ∈ domain46 := by decide +kernel

private theorem checked46_9 :
    ∀ a b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 46 [9,a.val,b.val,d.val] (observedNext 46 [9,a.val,b.val,d.val] c.val) c.val = true →
      observedNext 46 [9,a.val,b.val,d.val] c.val ∈ domain47 →
      [9,a.val,b.val,d.val] ∈ domain46 := by
  refine Fin.cases checked46_9_a00 ?_
  refine Fin.cases checked46_9_a01 ?_
  refine Fin.cases checked46_9_a02 ?_
  refine Fin.cases checked46_9_a03 ?_
  refine Fin.cases checked46_9_a04 ?_
  refine Fin.cases checked46_9_a05 ?_
  refine Fin.cases checked46_9_a06 ?_
  refine Fin.cases checked46_9_a07 ?_
  refine Fin.cases checked46_9_a08 ?_
  refine Fin.cases checked46_9_a09 ?_
  refine Fin.cases checked46_9_a10 ?_
  refine Fin.cases checked46_9_a11 ?_
  refine Fin.cases checked46_9_a12 ?_
  refine Fin.cases checked46_9_a13 ?_
  refine Fin.cases checked46_9_a14 ?_
  refine Fin.cases checked46_9_a15 ?_
  refine Fin.cases checked46_9_a16 ?_
  refine Fin.cases checked46_9_a17 ?_
  refine Fin.cases checked46_9_a18 ?_
  intro a
  exact Fin.elim0 a

private theorem checked47_13_a00 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,0,b.val,d.val] (observedNext 47 [13,0,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,0,b.val,d.val] c.val ∈ domain48 →
      [13,0,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a01 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,1,b.val,d.val] (observedNext 47 [13,1,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,1,b.val,d.val] c.val ∈ domain48 →
      [13,1,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a02 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,2,b.val,d.val] (observedNext 47 [13,2,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,2,b.val,d.val] c.val ∈ domain48 →
      [13,2,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a03 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,3,b.val,d.val] (observedNext 47 [13,3,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,3,b.val,d.val] c.val ∈ domain48 →
      [13,3,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a04 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,4,b.val,d.val] (observedNext 47 [13,4,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,4,b.val,d.val] c.val ∈ domain48 →
      [13,4,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a05 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,5,b.val,d.val] (observedNext 47 [13,5,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,5,b.val,d.val] c.val ∈ domain48 →
      [13,5,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a06 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,6,b.val,d.val] (observedNext 47 [13,6,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,6,b.val,d.val] c.val ∈ domain48 →
      [13,6,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a07 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,7,b.val,d.val] (observedNext 47 [13,7,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,7,b.val,d.val] c.val ∈ domain48 →
      [13,7,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a08 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,8,b.val,d.val] (observedNext 47 [13,8,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,8,b.val,d.val] c.val ∈ domain48 →
      [13,8,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a09 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,9,b.val,d.val] (observedNext 47 [13,9,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,9,b.val,d.val] c.val ∈ domain48 →
      [13,9,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a10 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,10,b.val,d.val] (observedNext 47 [13,10,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,10,b.val,d.val] c.val ∈ domain48 →
      [13,10,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a11 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,11,b.val,d.val] (observedNext 47 [13,11,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,11,b.val,d.val] c.val ∈ domain48 →
      [13,11,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a12 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,12,b.val,d.val] (observedNext 47 [13,12,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,12,b.val,d.val] c.val ∈ domain48 →
      [13,12,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a13 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,13,b.val,d.val] (observedNext 47 [13,13,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,13,b.val,d.val] c.val ∈ domain48 →
      [13,13,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a14 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,14,b.val,d.val] (observedNext 47 [13,14,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,14,b.val,d.val] c.val ∈ domain48 →
      [13,14,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a15 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,15,b.val,d.val] (observedNext 47 [13,15,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,15,b.val,d.val] c.val ∈ domain48 →
      [13,15,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a16 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,16,b.val,d.val] (observedNext 47 [13,16,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,16,b.val,d.val] c.val ∈ domain48 →
      [13,16,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a17 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,17,b.val,d.val] (observedNext 47 [13,17,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,17,b.val,d.val] c.val ∈ domain48 →
      [13,17,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13_a18 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,18,b.val,d.val] (observedNext 47 [13,18,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,18,b.val,d.val] c.val ∈ domain48 →
      [13,18,b.val,d.val] ∈ domain47 := by decide +kernel

private theorem checked47_13 :
    ∀ a b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,a.val,b.val,d.val] (observedNext 47 [13,a.val,b.val,d.val] c.val) c.val = true →
      observedNext 47 [13,a.val,b.val,d.val] c.val ∈ domain48 →
      [13,a.val,b.val,d.val] ∈ domain47 := by
  refine Fin.cases checked47_13_a00 ?_
  refine Fin.cases checked47_13_a01 ?_
  refine Fin.cases checked47_13_a02 ?_
  refine Fin.cases checked47_13_a03 ?_
  refine Fin.cases checked47_13_a04 ?_
  refine Fin.cases checked47_13_a05 ?_
  refine Fin.cases checked47_13_a06 ?_
  refine Fin.cases checked47_13_a07 ?_
  refine Fin.cases checked47_13_a08 ?_
  refine Fin.cases checked47_13_a09 ?_
  refine Fin.cases checked47_13_a10 ?_
  refine Fin.cases checked47_13_a11 ?_
  refine Fin.cases checked47_13_a12 ?_
  refine Fin.cases checked47_13_a13 ?_
  refine Fin.cases checked47_13_a14 ?_
  refine Fin.cases checked47_13_a15 ?_
  refine Fin.cases checked47_13_a16 ?_
  refine Fin.cases checked47_13_a17 ?_
  refine Fin.cases checked47_13_a18 ?_
  intro a
  exact Fin.elim0 a

private theorem checked48_7_a00 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,0,b.val,d.val] (observedNext 48 [7,0,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,0,b.val,d.val] c.val ∈ domain49 →
      [7,0,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a01 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,1,b.val,d.val] (observedNext 48 [7,1,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,1,b.val,d.val] c.val ∈ domain49 →
      [7,1,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a02 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,2,b.val,d.val] (observedNext 48 [7,2,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,2,b.val,d.val] c.val ∈ domain49 →
      [7,2,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a03 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,3,b.val,d.val] (observedNext 48 [7,3,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,3,b.val,d.val] c.val ∈ domain49 →
      [7,3,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a04 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,4,b.val,d.val] (observedNext 48 [7,4,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,4,b.val,d.val] c.val ∈ domain49 →
      [7,4,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a05 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,5,b.val,d.val] (observedNext 48 [7,5,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,5,b.val,d.val] c.val ∈ domain49 →
      [7,5,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a06 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,6,b.val,d.val] (observedNext 48 [7,6,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,6,b.val,d.val] c.val ∈ domain49 →
      [7,6,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a07 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,7,b.val,d.val] (observedNext 48 [7,7,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,7,b.val,d.val] c.val ∈ domain49 →
      [7,7,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a08 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,8,b.val,d.val] (observedNext 48 [7,8,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,8,b.val,d.val] c.val ∈ domain49 →
      [7,8,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a09 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,9,b.val,d.val] (observedNext 48 [7,9,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,9,b.val,d.val] c.val ∈ domain49 →
      [7,9,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a10 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,10,b.val,d.val] (observedNext 48 [7,10,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,10,b.val,d.val] c.val ∈ domain49 →
      [7,10,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a11 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,11,b.val,d.val] (observedNext 48 [7,11,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,11,b.val,d.val] c.val ∈ domain49 →
      [7,11,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a12 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,12,b.val,d.val] (observedNext 48 [7,12,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,12,b.val,d.val] c.val ∈ domain49 →
      [7,12,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a13 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,13,b.val,d.val] (observedNext 48 [7,13,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,13,b.val,d.val] c.val ∈ domain49 →
      [7,13,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a14 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,14,b.val,d.val] (observedNext 48 [7,14,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,14,b.val,d.val] c.val ∈ domain49 →
      [7,14,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a15 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,15,b.val,d.val] (observedNext 48 [7,15,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,15,b.val,d.val] c.val ∈ domain49 →
      [7,15,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a16 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,16,b.val,d.val] (observedNext 48 [7,16,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,16,b.val,d.val] c.val ∈ domain49 →
      [7,16,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a17 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,17,b.val,d.val] (observedNext 48 [7,17,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,17,b.val,d.val] c.val ∈ domain49 →
      [7,17,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7_a18 :
    ∀ b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,18,b.val,d.val] (observedNext 48 [7,18,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,18,b.val,d.val] c.val ∈ domain49 →
      [7,18,b.val,d.val] ∈ domain48 := by decide +kernel

private theorem checked48_7 :
    ∀ a b d : Fin 19, ∀ c : Fin 2,
      partialEdgeB 48 [7,a.val,b.val,d.val] (observedNext 48 [7,a.val,b.val,d.val] c.val) c.val = true →
      observedNext 48 [7,a.val,b.val,d.val] c.val ∈ domain49 →
      [7,a.val,b.val,d.val] ∈ domain48 := by
  refine Fin.cases checked48_7_a00 ?_
  refine Fin.cases checked48_7_a01 ?_
  refine Fin.cases checked48_7_a02 ?_
  refine Fin.cases checked48_7_a03 ?_
  refine Fin.cases checked48_7_a04 ?_
  refine Fin.cases checked48_7_a05 ?_
  refine Fin.cases checked48_7_a06 ?_
  refine Fin.cases checked48_7_a07 ?_
  refine Fin.cases checked48_7_a08 ?_
  refine Fin.cases checked48_7_a09 ?_
  refine Fin.cases checked48_7_a10 ?_
  refine Fin.cases checked48_7_a11 ?_
  refine Fin.cases checked48_7_a12 ?_
  refine Fin.cases checked48_7_a13 ?_
  refine Fin.cases checked48_7_a14 ?_
  refine Fin.cases checked48_7_a15 ?_
  refine Fin.cases checked48_7_a16 ?_
  refine Fin.cases checked48_7_a17 ?_
  refine Fin.cases checked48_7_a18 ?_
  intro a
  exact Fin.elim0 a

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
