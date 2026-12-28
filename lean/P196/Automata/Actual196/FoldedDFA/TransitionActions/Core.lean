import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.Orbit95

/-! Finite paths that refute equality of two word actions on a passing DFA. -/
namespace Fusion196.TransitionActions
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.LocalCounts
set_option autoImplicit false

def SameAction {N : Nat} (M : DFA N) (a b : List Nat) : Prop :=
  ∀ q, M.run q a = M.run q b

def insertAt (head body : List Nat) (tail : Word) : Word :=
  ⟨head ++ body ++ tail.pairs, tail.center⟩

theorem replace {N : Nat} (M : DFA N) (a b head : List Nat) (tail : Word)
    (eq : SameAction M a b) (h : M.accepts (insertAt head a tail)) :
    M.accepts (insertAt head b tail) := by
  change M.final (M.run M.start (head ++ a ++ tail.pairs)) tail.center = true at h
  change M.final (M.run M.start (head ++ b ++ tail.pairs)) tail.center = true
  simpa only [DFA.run_append, eq (M.run M.start head)] using h

inductive Move where
  | forward (destination : Word)
  | exchange (head : List Nat) (tail : Word) (reverse : Bool)

def check (a b : List Nat) (u : Word) : List Move → Bool
  | [] => decide (Ready u) && decide (FiniteBad u)
  | .forward v :: rest =>
      decide (Ready u) && decide (stepWord u = v) && check a b v rest
  | .exchange head tail false :: rest =>
      decide (u = insertAt head a tail) && check a b (insertAt head b tail) rest
  | .exchange head tail true :: rest =>
      decide (u = insertAt head b tail) && check a b (insertAt head a tail) rest

theorem check_sound {N : Nat} (M : DFA N) (I : Invariant M.accepts)
    (a b : List Nat) (eq : SameAction M a b)
    (u : Word) (moves : List Move) (h : check a b u moves = true) (ha : M.accepts u) :
    False := by
  induction moves generalizing u with
  | nil =>
    simp only [check, Bool.and_eq_true] at h
    exact I.safe u (of_decide_eq_true h.1) ha (of_decide_eq_true h.2)
  | cons m rest ih =>
    cases m with
    | forward v =>
      simp only [check, Bool.and_eq_true] at h
      have hv := I.step u (of_decide_eq_true h.1.1) ha
      rw [of_decide_eq_true h.1.2] at hv
      exact ih v h.2 hv
    | exchange head tail reverse =>
      cases reverse with
      | false =>
        simp only [check, Bool.and_eq_true] at h
        rw [of_decide_eq_true h.1] at ha
        exact ih _ h.2 (replace M a b head tail eq ha)
      | true =>
        simp only [check, Bool.and_eq_true] at h
        rw [of_decide_eq_true h.1] at ha
        exact ih _ h.2 (replace M b a head tail (fun q => (eq q).symm) ha)

structure Certificate where
  a : List Nat
  b : List Nat
  start : Word
  moves : List Move

def Certificate.key (c : Certificate) : List Nat × List Nat := (c.a,c.b)

def Certificate.valid (c : Certificate) : Bool :=
  decide (c.start ∈ (⟨[7], some 18⟩ : Word) :: to95) && check c.a c.b c.start c.moves

theorem row_sound {N : Nat} (M : DFA N) (I : Invariant M.accepts)
    (row : List Certificate) (h : row.all Certificate.valid = true) :
    ∀ key ∈ row.map Certificate.key, ¬ SameAction M key.1 key.2 := by
  intro key hk eq
  rcases List.mem_map.mp hk with ⟨c,hc,rfl⟩
  have h := List.all_eq_true.mp h c hc
  simp only [Certificate.valid, Bool.and_eq_true] at h
  have ha := along I _ _ to95_check I.seed _ (of_decide_eq_true h.1)
  exact check_sound M I c.a c.b eq c.start c.moves h.2 ha

#print axioms row_sound
end Fusion196.TransitionActions
