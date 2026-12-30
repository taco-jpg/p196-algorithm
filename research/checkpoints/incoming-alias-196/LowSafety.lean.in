import P196.FoldedDFAMonitor.TerminalSaturation.Least

/-!
A smaller safety condition for closed languages. Exceptional inputs still
produce immediate palindromes. Closure supplies their low successor, so a
global safety check need only reject all-low accepted words.
-/
namespace Fusion196.Incoming
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate Fusion196.TerminalSaturation
set_option autoImplicit false
set_option Elab.async false

/-- For the exceptional predecessor class every actual output digit is at
most two, including the added digit. Every new folded coefficient is at
most four, including a doubled center. -/
theorem exceptional_next_four (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (hhead : q 0 = 11) (hx : ∀ i, i < L → q i = 0 ∨ q i = 11) :
    carry q L = 1 ∧ ∀ i, i < nextWidth q L → nextColumns q L i ≤ 4 := by
  have hc := OverflowNormalizationNine.outer_large_overflow q L ha (by omega)
  have hd (j : Nat) : extended q L j ≤ 2 := by
    unfold extended
    split
    · rename_i hj
      have hb := carry_bounded q L ha.2.2.1 j (by omega)
      unfold output
      rcases hx j hj with h | h <;> omega
    · omega
  refine ⟨hc, ?_⟩
  intro i _
  simp only [nextColumns, hc, Nat.one_ne_zero, if_false, columnSum, reflected]
  exact Nat.add_le_add (hd _) (hd _)

/-- Only the exceptional subset of the closure obligations is needed for
the repair. The result applies to arbitrary predicates, including guards. -/
theorem language_safe_iff_low (P : Word → Prop)
    (hc : ∀ L q, Admissible L q → P (foldPrefix L q) → q 0 = 11 →
      (∀ i, i < L → q i = 0 ∨ q i = 11) →
      P (foldPrefix (nextWidth q L) (nextColumns q L))) :
    (∀ L q, Admissible L q → P (foldPrefix L q) → ¬ BadWord L q) ↔
      ∀ L q, Admissible L q → P (foldPrefix L q) → ¬ (∀ i, i < L → q i ≤ 9) := by
  constructor
  · intro h L q ha hp hlo
    exact h L q ha hp (.inl hlo)
  · intro h L q ha hp hb
    rcases hb with hlo | ⟨h0, hx⟩
    · exact h L q ha hp hlo
    · exact h _ _ (NormalizationBridge.admissible_next q L ha) (hc L q ha hp h0 hx)
        (fun i hi => Nat.le_trans ((exceptional_next_four L q ha h0 hx).2 i hi) (by decide))

variable {N : Nat}

theorem closed_safe_iff_low (M : DFA N) (hc : Closed M) :
    Safe M ↔ ∀ L q, Admissible L q → M.accepts (foldPrefix L q) →
      ¬ (∀ i, i < L → q i ≤ 9) :=
  language_safe_iff_low M.accepts (fun L q ha hp _ _ => hc L q ha hp)

def LowCell (M : DFA N) (u : Cell N) : Prop :=
  ∃ L q, Admissible L q ∧ (∀ i, i < L → q i ≤ 9) ∧ u = cell M (foldPrefix L q)

/-- At most one extra physical edge is required. In particular a forbidden
cell need not itself be a low cell. -/
theorem forbidden_to_low (M : DFA N) (u : Cell N) (h : Forbidden M u) :
    LowCell M u ∨ ∃ v, Edge M u v ∧ LowCell M v := by
  obtain ⟨L,q,ha,hb,rfl⟩ := h
  rcases hb with hlo | ⟨h0,hx⟩
  · exact .inl ⟨L,q,ha,hlo,rfl⟩
  · exact .inr ⟨_, ⟨L,q,ha,rfl,rfl⟩, _, _, NormalizationBridge.admissible_next q L ha,
      (fun i hi => Nat.le_trans ((exceptional_next_four L q ha h0 hx).2 i hi) (by decide)), rfl⟩

theorem forced_bad_iff_forced_low (M : DFA N) :
    (∃ u, Forced M u ∧ Forbidden M u) ↔ ∃ u, Forced M u ∧ LowCell M u := by
  constructor
  · rintro ⟨u,hf,hb⟩
    rcases forbidden_to_low M u hb with hl | ⟨v,he,hl⟩
    · exact ⟨u,hf,hl⟩
    · exact ⟨v,.next hf he,hl⟩
  · rintro ⟨u,hf,L,q,ha,hl,hc⟩
    exact ⟨u,hf,L,q,ha,.inl hl,hc⟩

/-- Same graph and original completion problem, with only the low cells
as terminal obstructions. -/
theorem completion_iff_no_low (M : DFA N) :
    (∃ mask, Safe (setFinal M mask) ∧ Closed (setFinal M mask) ∧
      (setFinal M mask).accepts seed) ↔
    ∀ u, Forced M u → ¬ LowCell M u := by
  rw [completion_iff]
  constructor
  · rintro h u hf ⟨L,q,ha,hl,he⟩
    exact h u hf ⟨L,q,ha,.inl hl,he⟩
  · intro h u hf hb
    obtain ⟨v,hv,hl⟩ := (forced_bad_iff_forced_low M).mp ⟨u,hf,hb⟩
    exact h v hv hl

end Fusion196.Incoming
