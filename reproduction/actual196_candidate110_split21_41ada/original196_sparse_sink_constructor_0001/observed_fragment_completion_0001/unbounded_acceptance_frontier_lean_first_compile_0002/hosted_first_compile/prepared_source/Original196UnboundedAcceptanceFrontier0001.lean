import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-!
Source-only frontier bridges, pending genuine compilation and kernel checking.

The first endpoint rules out every uniformly bounded accepted prefix language,
using the existing exact decimal width-growth theorem. It does not rule out
finite automata: a finite automaton can accept words of unbounded length.

The second endpoint records a limitation of a proposed triangular
common-suffix argument. A fixed finite palette of literal suffix/center
queries cannot witness infinitely many diagonal-positive,
earlier-row-negative tests. It does not exclude advanced residual arguments
whose effective queries are not in such a fixed palette.
-/

namespace Agent104.DFASafety.Original196UnboundedAcceptanceFrontier0001

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def seedWord : Word := ⟨[7], some 18⟩

def seedTrace (t : Nat) : Nat × (Nat → Nat) :=
  iterPairs (columns seedWord) (width seedWord) t

def traceWord (t : Nat) : Word :=
  foldPrefix (seedTrace t).1 (seedTrace t).2

private theorem seed_ready : Ready seedWord := by decide

private theorem trace_admissible (t : Nat) :
    Admissible (seedTrace t).1 (seedTrace t).2 :=
  CarryHistory.iterPairs_admissible (columns seedWord) (width seedWord) t
    (ready_admissible seed_ready)

private theorem trace_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) (t : Nat) :
    M.accepts (traceWord t) := by
  induction t with
  | zero =>
      change M.accepts (foldPrefix (width seedWord) (columns seedWord))
      rw [ready_fold seed_ready]
      exact hseed
  | succ t ih =>
      change M.accepts
        (foldPrefix (nextWidth (seedTrace t).2 (seedTrace t).1)
          (nextColumns (seedTrace t).2 (seedTrace t).1))
      exact hc _ _ (trace_admissible t) ih

/-- This is an actual seed orbit, not an inserted-word family.
For every pair-length bound and every starting time, there is a later
admissible accepted actual word beyond that bound. Safe is not needed. -/
theorem accepted_actual_words_unbounded_after {N : Nat} (M : DFA N)
    (hc : Closed M) (hseed : M.accepts ⟨[7], some 18⟩) (B T : Nat) :
    ∃ t, T ≤ t ∧ B < (traceWord t).pairs.length ∧
      Admissible (seedTrace t).1 (seedTrace t).2 ∧
      M.accepts (traceWord t) := by
  let t := 8 * (B + 1) + T + 5
  have hg := DecimalWidthGrowth.width_lower_bound
    (columns seedWord) (width seedWord) t (ready_admissible seed_ready)
  have hwidth : width seedWord = 3 := rfl
  change t + 4 * width seedWord ≤ 4 * (seedTrace t).1 + 4 at hg
  rw [hwidth] at hg
  have hlen : (traceWord t).pairs.length = (seedTrace t).1 / 2 := by
    simp only [traceWord, foldPrefix, List.length_ofFn]
  refine ⟨t, ?_, ?_, trace_admissible t, trace_accepted M hc hseed t⟩
  · dsimp [t]
    omega
  · rw [hlen]
    dsimp [t] at hg ⊢
    omega

/-- No original Closed seeded DFA can bound the pair length of all of its
admissible accepted words. This excludes the finite accepting prefix-tree
countermodel uniformly in its cutoff, but supplies no lower bound on N. -/
theorem no_bounded_accepted_prefix_language {N : Nat} (M : DFA N)
    (hc : Closed M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ¬ ∃ B, ∀ L q, Admissible L q →
      M.accepts (foldPrefix L q) → (foldPrefix L q).pairs.length ≤ B := by
  rintro ⟨B, hb⟩
  obtain ⟨t, _, hlarge, had, hac⟩ :=
    accepted_actual_words_unbounded_after M hc hseed B 0
  have hsmall := hb (seedTrace t).1 (seedTrace t).2 had hac
  change (traceWord t).pairs.length ≤ B at hsmall
  omega

/-- A triangular separating matrix needs infinitely many different literal
suffix/center queries. Finiteness of the DFA carrier is not the obstruction
used here; the existing finite pigeonhole theorem is applied to query IDs.

In particular, a cofinal recurrence result with a fixed finite palette of
literal residuals does not itself supply such a triangular matrix.
There is no restriction here on an argument using growing or time-dependent
effective queries, nor an assertion about arbitrary residual containment. -/
theorem finite_suffix_palette_cannot_be_triangular {N K : Nat} (M : DFA N)
    (prefixes : Nat → List Nat) (suffix : Fin K → List Nat)
    (center : Fin K → Option Nat) (query : Nat → Fin K)
    (hpositive : ∀ n, M.accepts
      ⟨prefixes n ++ suffix (query n), center (query n)⟩)
    (hnegative : ∀ i j, i < j → ¬ M.accepts
      ⟨prefixes i ++ suffix (query j), center (query j)⟩) : False := by
  let f : Fin (K + 1) → Fin K := fun i => query i.val
  have hinj : ∀ i j, f i = f j → i = j := by
    intro i j he
    have hquery : query i.val = query j.val := he
    have hij : ¬ i.val < j.val := by
      intro hlt
      apply hnegative i.val j.val hlt
      have hp := hpositive i.val
      rw [hquery] at hp
      exact hp
    have hji : ¬ j.val < i.val := by
      intro hlt
      apply hnegative j.val i.val hlt
      have hp := hpositive j.val
      rw [← hquery] at hp
      exact hp
    exact Fin.ext (by omega)
  have hbound := fin_injective_le (K + 1) K f hinj
  omega

end Agent104.DFASafety.Original196UnboundedAcceptanceFrontier0001
