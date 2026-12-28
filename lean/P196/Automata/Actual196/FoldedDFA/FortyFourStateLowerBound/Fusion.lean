import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Core

/-! Collision tests for the original decimal-196 full-word DFA.
    A guessed equality of prefix states lets us exchange the two prefixes
    before an arbitrary common suffix, at any point of a forced history. -/

namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

abbrev P := List Nat
inductive Move where
  | f (output : Word)
  | l (tail : Word)
  | r (tail : Word)

def add (p : P) (w : Word) : Word := ⟨p ++ w.pairs, w.center⟩

def test (a b : P) (w : Word) : List Move → Bool
  | [] => decide (Ready w) && decide (FiniteBad w)
  | .f v :: rest => decide (Ready w) && decide (stepWord w = v) && test a b v rest
  | .l s :: rest => decide (w = add a s) && test a b (add b s) rest
  | .r s :: rest => decide (w = add b s) && test a b (add a s) rest

variable {N : Nat} (M : DFA N)
def sep (a b : P) : Prop := M.run M.start a ≠ M.run M.start b

theorem splice {a b : P} (s : Word)
    (he : M.run M.start a = M.run M.start b)
    (h : M.accepts (add a s)) : M.accepts (add b s) := by
  change M.final (M.run M.start (a ++ s.pairs)) s.center = true at h
  change M.final (M.run M.start (b ++ s.pairs)) s.center = true
  rw [M.run_append, he] at h
  rwa [M.run_append]

theorem test_sound (hc : Closed M) (hs : Safe M)
    (a b : P) (w : Word) (ms : List Move) (ht : test a b w ms = true)
    (ha : M.accepts w) : sep M a b := by
  intro he
  induction ms generalizing w with
  | nil =>
    simp only [test, Bool.and_eq_true] at ht
    exact ready_bad_rejected M hs (of_decide_eq_true ht.1) (of_decide_eq_true ht.2) ha
  | cons m ms ih =>
    cases m with
    | f v =>
      simp only [test, Bool.and_eq_true] at ht
      have hv : stepWord w = v := of_decide_eq_true ht.1.2
      apply ih v ht.2
      rw [← hv]
      exact ready_step_accepted M hc (of_decide_eq_true ht.1.1) ha
    | l s =>
      simp only [test, Bool.and_eq_true] at ht
      rw [of_decide_eq_true ht.1] at ha
      exact ih _ ht.2 (splice M s he ha)
    | r s =>
      simp only [test, Bool.and_eq_true] at ht
      rw [of_decide_eq_true ht.1] at ha
      exact ih _ ht.2 (splice M s he.symm ha)

abbrev Trace := Word × List Move

def testRow (starts : List Word) (a : P) : List P → List Trace → Bool
  | [], [] => true
  | b :: bs, (w,ms) :: ts =>
    decide (w ∈ starts) && test a b w ms && testRow starts a bs ts
  | _, _ => false

theorem row_sound (hc : Closed M) (hs : Safe M)
    (starts : List Word) (ha : ∀ w ∈ starts, M.accepts w)
    (a : P) (bs : List P) (ts : List Trace) (ht : testRow starts a bs ts = true) :
    ∀ b ∈ bs, sep M a b := by
  induction bs generalizing ts with
  | nil => simp
  | cons b bs ih =>
    cases ts with
    | nil => simp [testRow] at ht
    | cons t ts =>
      rcases t with ⟨w,ms⟩
      simp only [testRow, Bool.and_eq_true] at ht
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst x
        exact test_sound M hc hs a b w ms ht.1.2 (ha w (of_decide_eq_true ht.1.1))
      · exact ih ts ht.2 _ h

theorem size_bound (ps : List P) (hp : List.Pairwise (sep M) ps) :
    ps.length ≤ N := by
  apply fin_injective_le ps.length N (fun i => M.run M.start (ps.get i))
  intro i j he
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · exact False.elim ((List.pairwise_iff_getElem.mp hp i.val j.val i.isLt j.isLt h) he)
  · exact Fin.ext h
  · exact False.elim ((List.pairwise_iff_getElem.mp hp j.val i.val j.isLt i.isLt h) he.symm)

#print axioms test_sound
#print axioms row_sound
#print axioms size_bound
end Fusion196
