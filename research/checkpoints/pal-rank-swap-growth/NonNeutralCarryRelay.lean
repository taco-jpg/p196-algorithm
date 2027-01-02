import P196.FoldedCarryTransducer.Definitions

/-! Exact physical carry-weighted paths through the first five growth events.
The fifth growth violates the mod-3 guard, not necessarily palindrome safety.
No all-time claim. -/
namespace Fusion196.NonNeutralCarryRelay
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 10000

inductive WeightedWalk : State → List Nat → List Nat → State → Nat → Prop
| nil (s : State) : WeightedWalk s [] [] s 0
| cons {s mid t : State} {q : Nat} {xs ys : List Nat} {w : Nat}
    (h : Transition s q mid) (rest : WeightedWalk mid xs ys t w) :
    WeightedWalk s (q :: xs) (emit s q mid.high :: ys) t (mid.low + s.high + w)

theorem walkAppend {s t r : State} {a b c d : List Nat} {u v : Nat}
    (h : WeightedWalk s a b t u) (j : WeightedWalk t c d r v) :
    WeightedWalk s (a ++ c) (b ++ d) r (u+v) := by
  induction h with
  | nil => simpa using j
  | cons h rest ih =>
    simpa only [List.cons_append, Nat.add_assoc] using WeightedWalk.cons h (ih j)

theorem loop9 (s : State) (h : Transition s 9 s) (e : emit s 9 s.high = 9)
    (w : s.low+s.high=1) (k : Nat) :
    WeightedWalk s (List.replicate k 9) (List.replicate k 9) s k := by
  induction k with
  | zero => exact WeightedWalk.nil s
  | succ k ih =>
    have z := WeightedWalk.cons h ih
    rw [e,w] at z
    simpa only [List.replicate_succ, Nat.add_comm 1 k, Nat.succ_eq_add_one] using z

def Complete (src dst : Word) (g C : Nat) : Prop :=
  g ≤ 1 ∧ ∃ (s : State) (out : List Nat) (w : Nat),
    WeightedWalk (initial g) src.pairs out s w ∧ Terminal s src.center ∧
    dst = ⟨out ++ (terminalExtra s src.center).toList, terminalCenter s src.center⟩ ∧
    C = w + (if src.center.isSome then s.high else 0)

def row0 (k : Nat) : Word := ⟨[18,15,9,9,9,9,9,9] ++ List.replicate k 9 ++ [9,9,3,1], none⟩
def row1 (k : Nat) : Word := ⟨[9,15,5,9,9,9,9,9] ++ List.replicate k 9 ++ [9,9,13,4], (some 2)⟩
def row2 (k : Nat) : Word := ⟨[10,5,11,15,9,9,9,9] ++ List.replicate k 9 ++ [9,9,3,8,6], none⟩
def row3 (k : Nat) : Word := ⟨[1,6,7,8,5,9,9,9] ++ List.replicate k 9 ++ [9,9,13,11,14], (some 12)⟩
def row4 (k : Nat) : Word := ⟨[2,12,14,16,11,9,9,9] ++ List.replicate k 9 ++ [9,9,7,4,10], (some 6)⟩
def row5 (k : Nat) : Word := ⟨[5,5,10,14,3,9,9,9] ++ List.replicate k 9 ++ [9,9,15,9,0], (some 14)⟩
def row6 (k : Nat) : Word := ⟨[10,11,1,9,8,9,9,9] ++ List.replicate k 9 ++ [9,9,10,9,2], (some 8)⟩
def row7 (k : Nat) : Word := ⟨[1,3,3,10,17,18,9,9] ++ List.replicate k 9 ++ [9,9,0,0,12,10], none⟩
def row8 (k : Nat) : Word := ⟨[2,6,7,1,16,17,9,9] ++ List.replicate k 9 ++ [9,9,1,1,5,2], none⟩
def row9 (k : Nat) : Word := ⟨[4,12,14,3,13,15,9,9] ++ List.replicate k 9 ++ [9,9,3,2,10,4], none⟩
def row10 (k : Nat) : Word := ⟨[9,5,9,8,7,11,9,9] ++ List.replicate k 9 ++ [9,9,7,5,0,9], none⟩
def row11 (k : Nat) : Word := ⟨[18,10,18,16,15,2,9,9] ++ List.replicate k 9 ++ [9,9,15,10,0,18], none⟩
def row12 (k : Nat) : Word := ⟨[9,10,10,16,13,8,12,9] ++ List.replicate k 9 ++ [9,9,5,7,1,9], (some 18)⟩

private theorem pre0 : WeightedWalk (initial 1) [18,15,9,9,9,9,9,9] [9,15,5,9,9,9,9,9] (⟨1,1,0,9,true⟩ : State) 10 :=
  (WeightedWalk.cons (q := 18) (s := (initial 1)) (mid := (⟨1,1,1,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 15) (s := (⟨1,1,1,9,true⟩ : State)) (mid := (⟨1,1,0,5,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,5,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,1,0,9,true⟩ : State))))))))))
private theorem post0 : WeightedWalk (⟨1,1,0,9,true⟩ : State) [9,9,3,1] [9,9,13,4] (⟨1,0,0,1,true⟩ : State) 2 :=
  (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 3) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,0,0,3,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 1) (s := (⟨1,0,0,3,true⟩ : State)) (mid := (⟨1,0,0,1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,0,0,1,true⟩ : State))))))
theorem step0 (k : Nat) : Complete (row0 k) (row1 k) 1 (12+k) := by
  have hl := loop9 (⟨1,1,0,9,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre0 hl) post0
  refine ⟨by decide, (⟨1,0,0,1,true⟩ : State), [9,15,5,9,9,9,9,9] ++ List.replicate k 9 ++ [9,9,13,4], (10+k)+2, hw, by simp only [row0]; decide, ?_, ?_⟩
  · simp [row0, row1, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row0]
    omega
private theorem pre1 : WeightedWalk (initial 1) [9,15,5,9,9,9,9,9] [10,5,11,15,9,9,9,9] (⟨1,0,1,0,true⟩ : State) 8 :=
  (WeightedWalk.cons (q := 9) (s := (initial 1)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 15) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,1,0,5,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 5) (s := (⟨1,1,0,5,true⟩ : State)) (mid := (⟨1,0,1,6,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,6,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,0,1,0,true⟩ : State))))))))))
private theorem post1 : WeightedWalk (⟨1,0,1,0,true⟩ : State) [9,9,13,4] [9,9,3,8] (⟨1,0,0,4,true⟩ : State) 4 :=
  (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 13) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,1,0,3,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 4) (s := (⟨1,1,0,3,true⟩ : State)) (mid := (⟨1,0,0,4,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,0,0,4,true⟩ : State))))))
theorem step1 (k : Nat) : Complete (row1 k) (row2 k) 1 (12+k) := by
  have hl := loop9 (⟨1,0,1,0,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre1 hl) post1
  refine ⟨by decide, (⟨1,0,0,4,true⟩ : State), [10,5,11,15,9,9,9,9] ++ List.replicate k 9 ++ [9,9,3,8], (8+k)+4, hw, by simp only [row1]; decide, ?_, ?_⟩
  · simp [row1, row2, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row1]
    omega
private theorem pre2 : WeightedWalk (initial 1) [10,5,11,15,9,9,9,9] [1,6,7,8,5,9,9,9] (⟨1,1,0,9,true⟩ : State) 10 :=
  (WeightedWalk.cons (q := 10) (s := (initial 1)) (mid := (⟨1,1,0,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 5) (s := (⟨1,1,0,0,true⟩ : State)) (mid := (⟨1,0,1,6,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 11) (s := (⟨1,0,1,6,true⟩ : State)) (mid := (⟨1,1,1,2,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 15) (s := (⟨1,1,1,2,true⟩ : State)) (mid := (⟨1,1,0,5,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,5,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,1,0,9,true⟩ : State))))))))))
private theorem post2 : WeightedWalk (⟨1,1,0,9,true⟩ : State) [9,9,3,8,6] [9,9,13,11,14] (⟨1,0,0,6,true⟩ : State) 2 :=
  (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 3) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,0,0,3,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 8) (s := (⟨1,0,0,3,true⟩ : State)) (mid := (⟨1,0,0,8,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 6) (s := (⟨1,0,0,8,true⟩ : State)) (mid := (⟨1,0,0,6,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,0,0,6,true⟩ : State)))))))
theorem step2 (k : Nat) : Complete (row2 k) (row3 k) 1 (12+k) := by
  have hl := loop9 (⟨1,1,0,9,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre2 hl) post2
  refine ⟨by decide, (⟨1,0,0,6,true⟩ : State), [1,6,7,8,5,9,9,9] ++ List.replicate k 9 ++ [9,9,13,11,14], (10+k)+2, hw, by simp only [row2]; decide, ?_, ?_⟩
  · simp [row2, row3, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row2]
    omega
private theorem pre3 : WeightedWalk (initial 0) [1,6,7,8,5,9,9,9] [2,12,14,16,11,9,9,9] (⟨0,0,1,-1,true⟩ : State) 3 :=
  (WeightedWalk.cons (q := 1) (s := (initial 0)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 6) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 7) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 8) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 5) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,0,1,-1,true⟩ : State))))))))))
private theorem post3 : WeightedWalk (⟨0,0,1,-1,true⟩ : State) [9,9,13,11,14] [9,9,7,4,10] (⟨0,1,1,-1,true⟩ : State) 8 :=
  (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 13) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 11) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 14) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,1,1,-1,true⟩ : State)))))))
theorem step3 (k : Nat) : Complete (row3 k) (row4 k) 0 (12+k) := by
  have hl := loop9 (⟨0,0,1,-1,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre3 hl) post3
  refine ⟨by decide, (⟨0,1,1,-1,true⟩ : State), [2,12,14,16,11,9,9,9] ++ List.replicate k 9 ++ [9,9,7,4,10], (3+k)+8, hw, by simp only [row3]; decide, ?_, ?_⟩
  · simp [row3, row4, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row3]
    omega
private theorem pre4 : WeightedWalk (initial 0) [2,12,14,16,11,9,9,9] [5,5,10,14,3,9,9,9] (⟨0,1,0,-1,true⟩ : State) 11 :=
  (WeightedWalk.cons (q := 2) (s := (initial 0)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 12) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 14) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 16) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 11) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,1,0,-1,true⟩ : State))))))))))
private theorem post4 : WeightedWalk (⟨0,1,0,-1,true⟩ : State) [9,9,7,4,10] [9,9,15,9,0] (⟨0,1,0,-1,true⟩ : State) 4 :=
  (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 7) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 4) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 10) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,1,0,-1,true⟩ : State)))))))
theorem step4 (k : Nat) : Complete (row4 k) (row5 k) 0 (15+k) := by
  have hl := loop9 (⟨0,1,0,-1,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre4 hl) post4
  refine ⟨by decide, (⟨0,1,0,-1,true⟩ : State), [5,5,10,14,3,9,9,9] ++ List.replicate k 9 ++ [9,9,15,9,0], (11+k)+4, hw, by simp only [row4]; decide, ?_, ?_⟩
  · simp [row4, row5, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row4]
    omega
private theorem pre5 : WeightedWalk (initial 0) [5,5,10,14,3,9,9,9] [10,11,1,9,8,9,9,9] (⟨0,0,1,-1,true⟩ : State) 7 :=
  (WeightedWalk.cons (q := 5) (s := (initial 0)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 5) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 10) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 14) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 3) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,0,1,-1,true⟩ : State))))))))))
private theorem post5 : WeightedWalk (⟨0,0,1,-1,true⟩ : State) [9,9,15,9,0] [9,9,10,9,2] (⟨0,0,1,-1,true⟩ : State) 5 :=
  (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 15) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 0) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,0,1,-1,true⟩ : State)))))))
theorem step5 (k : Nat) : Complete (row5 k) (row6 k) 0 (13+k) := by
  have hl := loop9 (⟨0,0,1,-1,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre5 hl) post5
  refine ⟨by decide, (⟨0,0,1,-1,true⟩ : State), [10,11,1,9,8,9,9,9] ++ List.replicate k 9 ++ [9,9,10,9,2], (7+k)+5, hw, by simp only [row5]; decide, ?_, ?_⟩
  · simp [row5, row6, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row5]
    omega
private theorem pre6 : WeightedWalk (initial 1) [10,11,1,9,8,9,9,9] [1,3,3,10,17,18,9,9] (⟨1,0,1,0,true⟩ : State) 7 :=
  (WeightedWalk.cons (q := 10) (s := (initial 1)) (mid := (⟨1,1,1,1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 11) (s := (⟨1,1,1,1,true⟩ : State)) (mid := (⟨1,1,0,1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 1) (s := (⟨1,1,0,1,true⟩ : State)) (mid := (⟨1,0,0,1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,0,1,true⟩ : State)) (mid := (⟨1,0,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 8) (s := (⟨1,0,0,9,true⟩ : State)) (mid := (⟨1,0,1,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,9,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,0,1,0,true⟩ : State))))))))))
private theorem post6 : WeightedWalk (⟨1,0,1,0,true⟩ : State) [9,9,10,9,2] [9,9,0,0,12] (⟨1,0,0,2,true⟩ : State) 5 :=
  (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 10) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,1,0,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,1,0,0,true⟩ : State)) (mid := (⟨1,1,0,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 2) (s := (⟨1,1,0,9,true⟩ : State)) (mid := (⟨1,0,0,2,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,0,0,2,true⟩ : State)))))))
theorem step6 (k : Nat) : Complete (row6 k) (row7 k) 1 (12+k) := by
  have hl := loop9 (⟨1,0,1,0,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre6 hl) post6
  refine ⟨by decide, (⟨1,0,0,2,true⟩ : State), [1,3,3,10,17,18,9,9] ++ List.replicate k 9 ++ [9,9,0,0,12], (7+k)+5, hw, by simp only [row6]; decide, ?_, ?_⟩
  · simp [row6, row7, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row6]
    omega
private theorem pre7 : WeightedWalk (initial 0) [1,3,3,10,17,18,9,9] [2,6,7,1,16,17,9,9] (⟨0,1,0,-1,true⟩ : State) 8 :=
  (WeightedWalk.cons (q := 1) (s := (initial 0)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 3) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 3) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 10) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 17) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 18) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,1,0,-1,true⟩ : State))))))))))
private theorem post7 : WeightedWalk (⟨0,1,0,-1,true⟩ : State) [9,9,0,0,12,10] [9,9,1,1,5,2] (⟨0,1,1,-1,true⟩ : State) 6 :=
  (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 0) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 0) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 12) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 10) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,1,1,-1,true⟩ : State))))))))
theorem step7 (k : Nat) : Complete (row7 k) (row8 k) 0 (14+k) := by
  have hl := loop9 (⟨0,1,0,-1,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre7 hl) post7
  refine ⟨by decide, (⟨0,1,1,-1,true⟩ : State), [2,6,7,1,16,17,9,9] ++ List.replicate k 9 ++ [9,9,1,1,5,2], (8+k)+6, hw, by simp only [row7]; decide, ?_, ?_⟩
  · simp [row7, row8, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row7]
    omega
private theorem pre8 : WeightedWalk (initial 0) [2,6,7,1,16,17,9,9] [4,12,14,3,13,15,9,9] (⟨0,1,0,-1,true⟩ : State) 6 :=
  (WeightedWalk.cons (q := 2) (s := (initial 0)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 6) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 7) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 1) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 16) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 17) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,1,0,-1,true⟩ : State))))))))))
private theorem post8 : WeightedWalk (⟨0,1,0,-1,true⟩ : State) [9,9,1,1,5,2] [9,9,3,2,10,4] (⟨0,0,0,-1,true⟩ : State) 2 :=
  (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 1) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 1) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 5) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 2) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,0,0,-1,true⟩ : State))))))))
theorem step8 (k : Nat) : Complete (row8 k) (row9 k) 0 (8+k) := by
  have hl := loop9 (⟨0,1,0,-1,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre8 hl) post8
  refine ⟨by decide, (⟨0,0,0,-1,true⟩ : State), [4,12,14,3,13,15,9,9] ++ List.replicate k 9 ++ [9,9,3,2,10,4], (6+k)+2, hw, by simp only [row8]; decide, ?_, ?_⟩
  · simp [row8, row9, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row8]
    omega
private theorem pre9 : WeightedWalk (initial 0) [4,12,14,3,13,15,9,9] [9,5,9,8,7,11,9,9] (⟨0,1,0,-1,true⟩ : State) 10 :=
  (WeightedWalk.cons (q := 4) (s := (initial 0)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 12) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 14) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 3) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 13) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 15) (s := (⟨0,1,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,1,0,-1,true⟩ : State))))))))))
private theorem post9 : WeightedWalk (⟨0,1,0,-1,true⟩ : State) [9,9,3,2,10,4] [9,9,7,5,0,9] (⟨0,0,0,-1,true⟩ : State) 4 :=
  (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 3) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 2) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 10) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 4) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,0,0,-1,true⟩ : State))))))))
theorem step9 (k : Nat) : Complete (row9 k) (row10 k) 0 (14+k) := by
  have hl := loop9 (⟨0,1,0,-1,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre9 hl) post9
  refine ⟨by decide, (⟨0,0,0,-1,true⟩ : State), [9,5,9,8,7,11,9,9] ++ List.replicate k 9 ++ [9,9,7,5,0,9], (10+k)+4, hw, by simp only [row9]; decide, ?_, ?_⟩
  · simp [row9, row10, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row9]
    omega
private theorem pre10 : WeightedWalk (initial 0) [9,5,9,8,7,11,9,9] [18,10,18,16,15,2,9,9] (⟨0,1,0,-1,true⟩ : State) 4 :=
  (WeightedWalk.cons (q := 9) (s := (initial 0)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 5) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 8) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 7) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,1,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 11) (s := (⟨0,0,1,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,1,0,-1,true⟩ : State))))))))))
private theorem post10 : WeightedWalk (⟨0,1,0,-1,true⟩ : State) [9,9,7,5,0,9] [9,9,15,10,0,18] (⟨0,0,0,-1,true⟩ : State) 2 :=
  (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,1,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 7) (s := (⟨0,1,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 5) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 0) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨0,0,0,-1,true⟩ : State)) (mid := (⟨0,0,0,-1,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨0,0,0,-1,true⟩ : State))))))))
theorem step10 (k : Nat) : Complete (row10 k) (row11 k) 0 (6+k) := by
  have hl := loop9 (⟨0,1,0,-1,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre10 hl) post10
  refine ⟨by decide, (⟨0,0,0,-1,true⟩ : State), [18,10,18,16,15,2,9,9] ++ List.replicate k 9 ++ [9,9,15,10,0,18], (4+k)+2, hw, by simp only [row10]; decide, ?_, ?_⟩
  · simp [row10, row11, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row10]
    omega
private theorem pre11 : WeightedWalk (initial 1) [18,10,18,16,15,2,9,9] [9,10,10,16,13,8,12,9] (⟨1,0,1,0,true⟩ : State) 12 :=
  (WeightedWalk.cons (q := 18) (s := (initial 1)) (mid := (⟨1,1,1,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 10) (s := (⟨1,1,1,9,true⟩ : State)) (mid := (⟨1,1,1,1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 18) (s := (⟨1,1,1,1,true⟩ : State)) (mid := (⟨1,1,1,9,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 16) (s := (⟨1,1,1,9,true⟩ : State)) (mid := (⟨1,1,1,7,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 15) (s := (⟨1,1,1,7,true⟩ : State)) (mid := (⟨1,1,0,5,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 2) (s := (⟨1,1,0,5,true⟩ : State)) (mid := (⟨1,0,1,3,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,3,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,0,1,0,true⟩ : State))))))))))
private theorem post11 : WeightedWalk (⟨1,0,1,0,true⟩ : State) [9,9,15,10,0,18] [9,9,5,7,1,9] (⟨1,1,1,9,true⟩ : State) 8 :=
  (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 9) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,0,1,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 15) (s := (⟨1,0,1,0,true⟩ : State)) (mid := (⟨1,1,1,6,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 10) (s := (⟨1,1,1,6,true⟩ : State)) (mid := (⟨1,1,0,0,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 0) (s := (⟨1,1,0,0,true⟩ : State)) (mid := (⟨1,0,1,1,true⟩ : State)) (by decide) (WeightedWalk.cons (q := 18) (s := (⟨1,0,1,1,true⟩ : State)) (mid := (⟨1,1,1,9,true⟩ : State)) (by decide) (WeightedWalk.nil (⟨1,1,1,9,true⟩ : State))))))))
theorem step11 (k : Nat) : Complete (row11 k) (row12 k) 1 (20+k) := by
  have hl := loop9 (⟨1,0,1,0,true⟩ : State) (by decide) (by decide) (by decide) k
  have hw := walkAppend (walkAppend pre11 hl) post11
  refine ⟨by decide, (⟨1,1,1,9,true⟩ : State), [9,10,10,16,13,8,12,9] ++ List.replicate k 9 ++ [9,9,5,7,1,9], (12+k)+8, hw, by simp only [row11]; decide, ?_, ?_⟩
  · simp [row11, row12, terminalExtra, terminalCenter, List.append_assoc]
  · simp [row11]
    omega

/-- All four initial growth events pass the mod-3 carry guard; fifth fails. -/
theorem initial_gate (j : Nat) : (12+3*j)%3=0 ∧ (20+3*j)%3≠0 := by omega
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms step4
#print axioms step5
#print axioms step6
#print axioms step7
#print axioms step8
#print axioms step9
#print axioms step10
#print axioms step11
#print axioms initial_gate
end Fusion196.NonNeutralCarryRelay
