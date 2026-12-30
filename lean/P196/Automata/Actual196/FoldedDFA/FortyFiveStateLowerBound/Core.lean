import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Fourth
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.Orbit95

/-! Finite case analysis for one remaining state beyond the 43-prefix basis. -/
namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false

def basis (fresh u : P) : List P := fresh :: u :: [11,0,15] :: anchors
def excluding (ps opts : List P) : List P := ps.filter (fun q => !(opts.contains q))

theorem covers {N : Nat} (M : DFA N) (hN : N ≤ 44) (ps : List P)
    (length : ps.length = 44) (hp : List.Pairwise (sep M) ps)
    (p : P) (opts : List P) (hr : ∀ q ∈ excluding ps opts, sep M p q) :
    ∃ q ∈ opts, M.run M.start p = M.run M.start q := by
  classical
  by_cases h : ∃ q ∈ opts, M.run M.start p = M.run M.start q
  · exact h
  · have hsep : ∀ q ∈ ps, sep M p q := by
      intro q hq he
      by_cases hm : q ∈ opts
      · exact h ⟨q, hm, he⟩
      · exact hr q (List.mem_filter.mpr ⟨hq, by simpa using hm⟩) he
    have h45 := size_bound M (p :: ps) (List.pairwise_cons.mpr ⟨hsep,hp⟩)
    simp only [List.length_cons, length] at h45
    exact False.elim (by omega)

inductive JointMove where
  | forward (w : Word)
  | swap (p q : P) (tail : Word)

def replay (eqs : List (P × P)) (w : Word) : List JointMove → Bool
  | [] => decide (Ready w) && decide (FiniteBad w)
  | .forward v :: rest => decide (Ready w) && decide (stepWord w = v) && replay eqs v rest
  | .swap p q tail :: rest => decide ((p,q) ∈ eqs) && decide (w = add p tail) &&
      replay eqs (add q tail) rest

theorem replay_sound {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (eqs : List (P × P))
    (he : ∀ k ∈ eqs, M.run M.start k.1 = M.run M.start k.2)
    (w : Word) (moves : List JointMove)
    (ht : replay eqs w moves = true) (ha : M.accepts w) : False := by
  induction moves generalizing w with
  | nil =>
    simp only [replay, Bool.and_eq_true] at ht
    exact ready_bad_rejected M hs (of_decide_eq_true ht.1) (of_decide_eq_true ht.2) ha
  | cons m ms ih =>
    cases m with
    | forward v =>
      simp only [replay, Bool.and_eq_true] at ht
      apply ih v ht.2
      rw [← of_decide_eq_true ht.1.2]
      exact ready_step_accepted M hc (of_decide_eq_true ht.1.1) ha
    | swap p q tail =>
      simp only [replay, Bool.and_eq_true] at ht
      rw [of_decide_eq_true ht.1.2] at ha
      exact ih _ ht.2 (splice M tail (he (p,q) (of_decide_eq_true ht.1.1)) ha)

abbrev starts : List Word := ⟨[7], some 18⟩ :: Fusion196.LocalCounts.to95

theorem starts_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) : ∀ w ∈ starts, M.accepts w :=
  forwardChain_accepted M hc _ _ Fusion196.LocalCounts.to95_check hseed

#print axioms replay_sound
end Fusion196.FortyFive
