import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.All

/-! A case split on the first prefix outside a separated list.
The previous separation rows remain useful even with one more state. -/
namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option autoImplicit false

theorem old_options {N : Nat} (M : DFA N) (ps : List P) (hp : List.Pairwise (sep M) ps)
    (p : P) (opts : List P) (hr : ∀ q ∈ excluding ps opts, sep M p q)
    (hfresh : List.Pairwise (sep M) (p :: ps) → False) :
    ∃ q ∈ opts, M.run M.start p = M.run M.start q := by
  classical
  by_cases h : ∃ q ∈ opts, M.run M.start p = M.run M.start q
  · exact h
  · have hsep : ∀ q ∈ ps, sep M p q := by
      intro q hq he
      by_cases hm : q ∈ opts
      · exact h ⟨q, hm, he⟩
      · exact hr q (List.mem_filter.mpr ⟨hq, by simpa using hm⟩) he
    exact False.elim (hfresh (List.pairwise_cons.mpr ⟨hsep,hp⟩))

theorem options45 {N : Nat} (M : DFA N) (hN : N ≤ 45) (ps : List P)
    (length : ps.length = 45) (hp : List.Pairwise (sep M) ps)
    (p : P) (opts banned : List P) (hr : ∀ q ∈ banned, sep M p q)
    (sub : (excluding ps opts).all (fun q => banned.contains q) = true) :
    ∃ q ∈ opts, M.run M.start p = M.run M.start q := by
  refine old_options M ps hp p opts ?_ ?_
  · intro q hq
    exact hr q (by simpa using List.all_eq_true.mp sub q hq)
  · intro h
    have h46 := size_bound M (p :: ps) h
    simp only [List.length_cons, length] at h46
    omega

end Fusion196.FortySix
