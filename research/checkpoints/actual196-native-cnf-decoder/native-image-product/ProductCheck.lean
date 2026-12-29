import ProductSaturate
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
open Agent107.FoldedDFA
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Saturate
variable {A : Type} [DecidableEq A]
def listAdvance (xs : List A) (e : A → A → Bool) (seen : List A) : List A :=
  xs.filter fun b => decide (b ∈ seen) || seen.any (fun a => e a b)
def listFlags (xs : List A) (e : A → A → Bool) (a0 : A) : Nat → List A
  | 0 => [a0]
  | n+1 => listAdvance xs e (listFlags xs e a0 n)
theorem listFlags_iff (xs : List A) (all : ∀ a, a ∈ xs) (e : A → A → Bool) (a0 : A)
    (n : Nat) (b : A) : b ∈ listFlags xs e a0 n ↔ flags xs e a0 n b = true := by
  induction n generalizing b with
  | zero => simp [listFlags,flags]
  | succ n ih =>
    change b ∈ listAdvance xs e (listFlags xs e a0 n) ↔ advance xs e (flags xs e a0 n) b = true
    simp only [listAdvance,List.mem_filter,advance,Bool.or_eq_true,List.any_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,all b,true_and]
    rw [ih b]
    constructor
    · rintro (h | ⟨a,ha,he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,all a,((ih a).mp ha),he⟩
    · rintro (h | ⟨a,_,ha,he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,(ih a).mpr ha,he⟩
theorem listFull_iff (xs : List A) (all : ∀ a, a ∈ xs) (e : A → A → Bool) (a0 b : A) :
    b ∈ listFlags xs e a0 xs.length ↔ Walk e a0 b :=
  (listFlags_iff xs all e a0 xs.length b).trans (full_iff xs all e a0 b)
end Saturate
variable {N K : Nat}
theorem walk_reached (M : DFA N) (P : DFA K) (a : Cell N K) :
    Saturate.Walk (edge M P) (origin M P) a ↔ Reached M P a := by
  constructor
  · intro h
    induction h with
    | start => exact Reached.init
    | more _ he ih => exact Reached.next ih he
  · intro h
    induction h with
    | init => exact Saturate.Walk.start
    | next _ he ih => exact Saturate.Walk.more ih he
def reachedList (M : DFA N) (P : DFA K) : List (Cell N K) :=
  Saturate.listFlags (cells N K) (edge M P) (origin M P) ((cells N K).length)
theorem reachedList_iff (M : DFA N) (P : DFA K) (a : Cell N K) :
    a ∈ reachedList M P ↔ Reached M P a :=
  (Saturate.listFull_iff (cells N K) all_cells (edge M P) (origin M P) a).trans (walk_reached M P a)
def checkImageInclusion (M : DFA N) (P : DFA K) : Bool :=
  (reachedList M P).all fun a => !(clash M P a)
theorem checkImageInclusion_iff (M : DFA N) (P : DFA K) :
    checkImageInclusion M P = true ↔ Includes (image M) P := by
  rw [includes_iff_no_clash]
  simp only [checkImageInclusion,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro h a ha
    exact h a ((reachedList_iff M P a).2 ha)
  · intro h a ha
    exact h a ((reachedList_iff M P a).1 ha)
theorem checkImageInclusion_false (M : DFA N) (P : DFA K) :
    checkImageInclusion M P = false ↔ ∃ w, (image M).accepts w ∧ ¬ P.accepts w := by
  constructor
  · intro h
    classical
    have hn : ¬ Includes (image M) P := by
      intro hi
      have hh := (checkImageInclusion_iff M P).2 hi
      rw [h] at hh
      contradiction
    apply Classical.byContradiction
    intro hh
    apply hn
    intro w hw
    apply Classical.byContradiction
    intro hp
    exact hh ⟨w,hw,hp⟩
  · rintro ⟨w,hw,hn⟩
    cases he : checkImageInclusion M P with
    | false => rfl
    | true => exact False.elim (hn ((checkImageInclusion_iff M P).1 he w hw))
#print axioms Saturate.listFlags_iff
#print axioms Saturate.listFull_iff
#print axioms walk_reached
#print axioms reachedList_iff
#print axioms checkImageInclusion_iff
#print axioms checkImageInclusion_false
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
