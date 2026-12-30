import P196.Automata.Actual196.FoldedDFA.ForcedTransitionCollisions.Loops

namespace Fusion196.Loops
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false

def injectiveLetter {N : Nat} (M : DFA N) (x : Nat) : Prop :=
  ∀ i j : Fin N, M.step i x = M.step j x → i = j

variable {N : Nat} {M : DFA N} {x : Nat}

theorem reps (i j x : Nat) : List.replicate (i+j) x =
    List.replicate i x ++ List.replicate j x := by
  induction i with
  | zero => simp
  | succ i ih => simp only [Nat.succ_add, List.replicate_succ, ih, List.cons_append]

theorem cancel (h : injectiveLetter M x) (n : Nat) (a b : Fin N)
    (he : M.run a (List.replicate n x) = M.run b (List.replicate n x)) : a = b := by
  induction n generalizing a b with
  | zero => exact he
  | succ n ih =>
    rw [List.replicate_succ] at he
    exact h _ _ (ih _ _ he)

/-- On a finite set an injective letter returns every starting state
    at some arbitrarily large positive repeat count. -/
theorem long_return (h : injectiveLetter M x) (q : Fin N) (k : Nat) :
    ∃ n : Nat, M.run q (List.replicate (k+n) x) = q := by
  apply Classical.byContradiction
  intro hnone
  let f : Fin (N+1) → Fin N := fun i => M.run q (List.replicate (i.val*k) x)
  have hlt : ∀ i j : Fin (N+1), i.val < j.val → f i ≠ f j := by
    intro i j hij he
    have hle := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val from hij)
    rw [Nat.add_mul, Nat.one_mul] at hle
    let r := j.val*k - (i.val*k + k)
    have heq : j.val*k = k + r + i.val*k := by dsimp [r]; omega
    change M.run q (List.replicate (i.val*k) x) = M.run q (List.replicate (j.val*k) x) at he
    rw [heq, reps, DFA.run_append] at he
    exact hnone ⟨r, cancel h _ _ _ he.symm⟩
  have hinj : ∀ i j, f i = f j → i = j := by
    intro i j he
    have hi : ¬i.val < j.val := fun ht => hlt i j ht he
    have hj : ¬j.val < i.val := fun ht => hlt j i ht he.symm
    exact Fin.ext (by omega)
  have := fin_injective_le _ _ f hinj
  omega

structure Trial where
  front : List Nat
  back : List Nat
  cen : Option Nat
  leftCount : Nat
  rightCount : Nat
  path : List (Witness × Strip)

def Trial.input (u : Trial) : Word := ⟨u.front ++ u.back, u.cen⟩
def Trial.start (u : Trial) (x : Nat) : Strip :=
  ⟨u.front ++ List.replicate u.leftCount x, x, List.replicate u.rightCount x ++ u.back, u.cen⟩
def valid (x : Nat) (u : Trial) : Bool :=
  decide (u.input ∈ (⟨[7], some 18⟩ : Word) :: firstWords) && check (u.start x) u.path

variable {B : BooleanDFA N} {raw : Fin N → MonitorState → Bool}
  {rb : State → Fin N → Fin N → Bool}

theorem no_return (pass : checkBooleanCertificate196 B raw rb = true)
    (u : Trial) (hv : valid x u = true) (n : Nat) :
    B.toDFA.run (B.toDFA.run B.toDFA.start u.front)
      (List.replicate (u.leftCount + u.rightCount + n) x) ≠ B.toDFA.run B.toDFA.start u.front := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  obtain ⟨ho, hs, hh, hi⟩ := pass
  have h := (checkHorn_iff B.toDFA rb).mp hh
  have g := guard_ok hs ((checkOneHot_iff B).mp ho)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hacc := initial_accept B.toDFA
    (horn_next_closed B.toDFA (fun s a b => rb s a b = true) h)
    ((checkActual196Seed_iff B).mp hi) u.input hv.1
  intro he
  apply check_ok g h _ _ hv.2 n
  simp only [DFA.accepts, Strip.word, Trial.start, Trial.input, DFA.run_append] at hacc ⊢
  rw [show u.leftCount + u.rightCount + n = u.leftCount + n + u.rightCount by omega,
      reps, reps, DFA.run_append, DFA.run_append] at he
  rwa [he]

theorem noninjective (pass : checkBooleanCertificate196 B raw rb = true)
    (u : Trial) (hv : valid x u = true) : ¬ injectiveLetter B.toDFA x := by
  intro hi
  obtain ⟨n,hn⟩ := long_return hi (B.toDFA.run B.toDFA.start u.front) (u.leftCount + u.rightCount)
  exact no_return pass u hv n hn

#print axioms no_return
#print axioms noninjective
end Fusion196.Loops
