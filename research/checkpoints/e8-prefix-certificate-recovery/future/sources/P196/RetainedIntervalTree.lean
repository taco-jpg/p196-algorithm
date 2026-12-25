import Std

/-! Ordered retained indices with a structural select/lookup inverse.
Every split partitions an interval into disjoint left and right intervals.
Literal data and complete graph/rank checks remain separate obligations. -/
namespace P196.RetainedIntervalTree
set_option autoImplicit false
set_option Elab.async false

inductive Tree : Nat → Nat → Type where
  | skip (n : Nat) : Tree n 0
  | keep (n : Nat) : Tree n n
  | join {nl nr kl kr : Nat} :
      Tree nl kl → Tree nr kr → Tree (nl+nr) (kl+kr)

private def leftFin {n : Nat} (m : Nat) (i : Fin n) : Fin (n+m) :=
  ⟨i.val, by have := i.isLt; omega⟩

private def rightFin (n : Nat) {m : Nat} (i : Fin m) : Fin (n+m) :=
  ⟨n+i.val, by have := i.isLt; omega⟩

def select : {n k : Nat} → Tree n k → Fin k → Fin n
  | _, _, .skip _, j => Fin.elim0 j
  | _, _, .keep _, j => j
  | _, _, @Tree.join nl nr kl kr L R, j =>
      if h : j.val<kl then
        leftFin nr (select L ⟨j.val,h⟩)
      else
        rightFin nl (select R ⟨j.val-kl,by have := j.isLt; omega⟩)

def lookup : {n k : Nat} → Tree n k → Fin n → Option (Fin k)
  | _, _, .skip _, _ => none
  | _, _, .keep _, i => some i
  | _, _, @Tree.join nl nr kl kr L R, i =>
      if h : i.val<nl then
        (lookup L ⟨i.val,h⟩).map (leftFin kr)
      else
        (lookup R ⟨i.val-nl,by have := i.isLt; omega⟩).map (rightFin kl)

private theorem select_left {nl nr kl kr : Nat}
    (L : Tree nl kl) (R : Tree nr kr) (j : Fin kl) :
    select (.join L R) (leftFin kr j) = leftFin nr (select L j) := by
  simp only [select, leftFin, dif_pos j.isLt]

private theorem select_right {nl nr kl kr : Nat}
    (L : Tree nl kl) (R : Tree nr kr) (j : Fin kr) :
    select (.join L R) (rightFin kl j) = rightFin nl (select R j) := by
  have hn : ¬kl+j.val<kl := by omega
  simp only [select, rightFin, dif_neg hn, Nat.add_sub_cancel_left]

private theorem lookup_left {nl nr kl kr : Nat}
    (L : Tree nl kl) (R : Tree nr kr) (i : Fin nl) :
    lookup (.join L R) (leftFin nr i) = (lookup L i).map (leftFin kr) := by
  simp only [lookup, leftFin, dif_pos i.isLt]

private theorem lookup_right {nl nr kl kr : Nat}
    (L : Tree nl kl) (R : Tree nr kr) (i : Fin nr) :
    lookup (.join L R) (rightFin nl i) = (lookup R i).map (rightFin kl) := by
  have hn : ¬nl+i.val<nl := by omega
  simp only [lookup, rightFin, dif_neg hn, Nat.add_sub_cancel_left]

/-- The exact inverse used by the canonical nineteen-fiber domain. -/
theorem lookup_select {n k : Nat} (T : Tree n k) :
    ∀ j : Fin k, lookup T (select T j) = some j := by
  induction T with
  | skip n =>
      intro j
      exact Fin.elim0 j
  | keep n =>
      intro j
      rfl
  | @join nl nr kl kr L R ihL ihR =>
      intro j
      by_cases hj : j.val<kl
      · let u : Fin kl := ⟨j.val,hj⟩
        have he : leftFin kr u=j := by apply Fin.ext; rfl
        rw [←he, select_left, lookup_left, ihL]
        rfl
      · let u : Fin kr := ⟨j.val-kl,by have := j.isLt; omega⟩
        have he : rightFin kl u=j := by
          apply Fin.ext
          change kl+(j.val-kl)=j.val
          omega
        rw [←he, select_right, lookup_right, ihR]
        rfl

#print axioms lookup_select
end P196.RetainedIntervalTree
