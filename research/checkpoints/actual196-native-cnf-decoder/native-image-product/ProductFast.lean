import ProductSparse
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
open Agent107.FoldedDFA
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Sparse
variable {A : Type} [DecidableEq A]
def addNew (seen : List A) (a : A) : List A :=
  if a ∈ seen then seen else a::seen
theorem mem_addNew (seen : List A) (a b : A) :
    b ∈ addNew seen a ↔ b ∈ seen ∨ b = a := by
  unfold addNew
  split
  next h => exact ⟨Or.inl,fun hh => hh.elim id (fun he => he.symm ▸ h)⟩
  next h => simp [or_comm]
def addMany : List A → List A → List A
  | seen,[] => seen
  | seen,a::as => addMany (addNew seen a) as
theorem mem_addMany (seen as : List A) (b : A) :
    b ∈ addMany seen as ↔ b ∈ seen ∨ b ∈ as := by
  induction as generalizing seen with
  | nil => simp [addMany]
  | cons a as ih =>
    rw [addMany,ih,mem_addNew,List.mem_cons]
    exact or_assoc
def grow (succ : A → List A) (seen : List A) : List A :=
  addMany seen (seen.flatMap succ)
theorem mem_grow (succ : A → List A) (seen : List A) (b : A) :
    b ∈ grow succ seen ↔ b ∈ seen ∨ ∃ a, a ∈ seen ∧ b ∈ succ a := by
  rw [grow,mem_addMany,List.mem_flatMap]
def iterate (succ : A → List A) (seen : List A) : Nat → List A
  | 0 => seen
  | n+1 => grow succ (iterate succ seen n)
def fast (succ : A → List A) : Nat → List A → List A
  | 0,seen => seen
  | n+1,seen =>
    let ss := grow succ seen
    if ss = seen then seen else fast succ n ss
theorem iterate_comm (succ : A → List A) (seen : List A) (n : Nat) :
    iterate succ (grow succ seen) n = grow succ (iterate succ seen n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate,ih]
theorem iterate_stable (succ : A → List A) (seen : List A) (h : grow succ seen = seen) (n : Nat) :
    iterate succ seen n = seen := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate,ih,h]
theorem fast_exact (succ : A → List A) (n : Nat) (seen : List A) :
    fast succ n seen = iterate succ seen n := by
  induction n generalizing seen with
  | zero => rfl
  | succ n ih =>
    simp only [fast]
    split
    next h => exact (iterate_stable succ seen h (n+1)).symm
    next _ => rw [ih,iterate_comm,iterate]
theorem iterate_iff (xs : List A) (all : ∀ a, a ∈ xs) (e : A → A → Bool)
    (succ : A → List A) (hs : ∀ a b, b ∈ succ a ↔ e a b = true)
    (a0 b : A) (n : Nat) :
    b ∈ iterate succ [a0] n ↔ Saturate.flags xs e a0 n b = true := by
  induction n generalizing b with
  | zero => simp [iterate,Saturate.flags]
  | succ n ih =>
    rw [iterate,mem_grow]
    change _ ↔ Saturate.advance xs e (Saturate.flags xs e a0 n) b = true
    simp only [Saturate.advance,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true]
    rw [ih b]
    constructor
    · rintro (h | ⟨a,ha,he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,all a,(ih a).mp ha,(hs a b).mp he⟩
    · rintro (h | ⟨a,_,ha,he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,(ih a).mpr ha,(hs a b).mpr he⟩
end Sparse
variable {N K : Nat}
def sparseReached (M : DFA N) (P : DFA K) : List (Cell N K) :=
  Sparse.fast (successors M P) ((45*N+2)*K) [origin M P]
theorem sparseReached_iff (M : DFA N) (P : DFA K) (a : Cell N K) :
    a ∈ sparseReached M P ↔ Reached M P a := by
  rw [sparseReached,Sparse.fast_exact,←cell_count]
  exact (Sparse.iterate_iff (cells N K) all_cells (edge M P) (successors M P)
    (successors_iff M P) (origin M P) a _).trans
    ((Saturate.full_iff (cells N K) all_cells (edge M P) (origin M P) a).trans (walk_reached M P a))
def checkSparse (M : DFA N) (P : DFA K) : Bool :=
  (sparseReached M P).all fun a => !(clash M P a)
theorem checkSparse_iff (M : DFA N) (P : DFA K) : checkSparse M P = true ↔ Includes (image M) P := by
  rw [includes_iff_no_clash]
  simp only [checkSparse,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro h a ha
    exact h a ((sparseReached_iff M P a).2 ha)
  · intro h a ha
    exact h a ((sparseReached_iff M P a).1 ha)
def checkCert (M : DFA N) (P : DFA K) (seen : List (Cell N K)) : Bool :=
  decide (origin M P ∈ seen) &&
  seen.all (fun a => !(clash M P a) && (successors M P a).all (fun b => decide (b ∈ seen)))
theorem checkCert_sound (M : DFA N) (P : DFA K) (seen : List (Cell N K))
    (h : checkCert M P seen = true) : Includes (image M) P := by
  simp only [checkCert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] at h
  rw [includes_iff_no_clash]
  intro a ha
  have hm : a ∈ seen := by
    induction ha with
    | init => exact h.1
    | next _ he ih => exact (h.2 _ ih).2 _ ((successors_iff M P _ _).2 he)
  exact (h.2 a hm).1
theorem checkCert_complete (M : DFA N) (P : DFA K) (h : Includes (image M) P) :
    checkCert M P (sparseReached M P) = true := by
  simp only [checkCert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',sparseReached_iff]
  refine ⟨Reached.init,?_⟩
  intro a ha
  exact ⟨(includes_iff_no_clash M P).1 h a ha,fun b hb => Reached.next ha ((successors_iff M P _ _).1 hb)⟩
#print axioms Sparse.mem_addMany
#print axioms Sparse.mem_grow
#print axioms Sparse.fast_exact
#print axioms Sparse.iterate_iff
#print axioms sparseReached_iff
#print axioms checkSparse_iff
#print axioms checkCert_sound
#print axioms checkCert_complete
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
