import P196.OriginalCountObserver.ThirdModElevenAliasExclusion

/-!
Exact causal classification of the 39 literal candidates at qqengjchA.
The parent coverage theorem is reused unchanged. Each inverse calculation
retains both original width/parity branches and all terminal conditions.
This module classifies the displayed finite list; it does not assert
that the list exhausts an observer fibre, or that the eight survivors
are safe at future times.
-/
namespace P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard (V)
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Target, unique parent, unique grandparent. -/
private def inverseRows : List (Word × Word × Word) :=
[
  (⟨[12, 16, 8, 17, 2, 9, 6, 3], none⟩, ⟨[6, 8, 4, 8, 11, 9, 2, 11], none⟩, ⟨[3, 4, 2, 4, 5, 9, 11, 5], none⟩),
  (⟨[16, 16, 4, 17, 2, 9, 6, 3], none⟩, ⟨[8, 8, 2, 8, 11, 9, 2, 11], none⟩, ⟨[4, 4, 1, 4, 5, 9, 11, 5], none⟩),
  (⟨[17, 0, 5, 13, 2, 9, 6, 3], none⟩, ⟨[8, 10, 2, 6, 11, 9, 2, 11], none⟩, ⟨[4, 5, 1, 3, 5, 9, 11, 5], none⟩),
  (⟨[12, 16, 4, 17, 6, 9, 6, 3], none⟩, ⟨[6, 8, 2, 8, 13, 9, 2, 11], none⟩, ⟨[3, 4, 1, 4, 6, 9, 11, 5], none⟩),
  (⟨[16, 16, 0, 17, 6, 9, 6, 3], none⟩, ⟨[8, 8, 0, 8, 13, 9, 2, 11], none⟩, ⟨[4, 4, 0, 4, 6, 9, 11, 5], none⟩),
  (⟨[12, 12, 5, 1, 7, 9, 6, 3], none⟩, ⟨[6, 6, 2, 10, 13, 9, 2, 11], none⟩, ⟨[3, 3, 1, 5, 6, 9, 11, 5], none⟩),
  (⟨[14, 7, 13, 4, 9, 9, 14, 3], none⟩, ⟨[7, 3, 16, 11, 14, 9, 6, 11], none⟩, ⟨[3, 11, 17, 15, 6, 9, 13, 5], none⟩),
  (⟨[14, 11, 13, 0, 9, 9, 14, 3], none⟩, ⟨[7, 5, 16, 9, 14, 9, 6, 11], none⟩, ⟨[3, 12, 17, 14, 6, 9, 13, 5], none⟩),
  (⟨[18, 15, 4, 16, 12, 9, 14, 3], none⟩, ⟨[9, 7, 12, 7, 16, 9, 6, 11], none⟩, ⟨[4, 13, 15, 13, 7, 9, 13, 5], none⟩),
  (⟨[10, 3, 13, 8, 13, 9, 14, 3], none⟩, ⟨[5, 1, 16, 13, 16, 9, 6, 11], none⟩, ⟨[2, 10, 17, 16, 7, 9, 13, 5], none⟩),
  (⟨[10, 7, 13, 4, 13, 9, 14, 3], none⟩, ⟨[5, 3, 16, 11, 16, 9, 6, 11], none⟩, ⟨[2, 11, 17, 15, 7, 9, 13, 5], none⟩),
  (⟨[18, 3, 5, 8, 13, 9, 14, 3], none⟩, ⟨[9, 1, 12, 13, 16, 9, 6, 11], none⟩, ⟨[4, 10, 15, 16, 7, 9, 13, 5], none⟩),
  (⟨[18, 7, 5, 4, 13, 9, 14, 3], none⟩, ⟨[9, 3, 12, 11, 16, 9, 6, 11], none⟩, ⟨[4, 11, 15, 15, 7, 9, 13, 5], none⟩),
  (⟨[18, 11, 5, 0, 13, 9, 14, 3], none⟩, ⟨[9, 5, 12, 9, 16, 9, 6, 11], none⟩, ⟨[4, 12, 15, 14, 7, 9, 13, 5], none⟩),
  (⟨[18, 15, 0, 16, 16, 9, 14, 3], none⟩, ⟨[9, 7, 10, 7, 18, 9, 6, 11], none⟩, ⟨[4, 13, 14, 13, 8, 9, 13, 5], none⟩),
  (⟨[14, 3, 5, 8, 17, 9, 14, 3], none⟩, ⟨[7, 1, 12, 13, 18, 9, 6, 11], none⟩, ⟨[3, 10, 15, 16, 8, 9, 13, 5], none⟩),
  (⟨[14, 7, 5, 4, 17, 9, 14, 3], none⟩, ⟨[7, 3, 12, 11, 18, 9, 6, 11], none⟩, ⟨[3, 11, 15, 15, 8, 9, 13, 5], none⟩),
  (⟨[18, 3, 1, 8, 17, 9, 14, 3], none⟩, ⟨[9, 1, 10, 13, 18, 9, 6, 11], none⟩, ⟨[4, 10, 14, 16, 8, 9, 13, 5], none⟩),
  (⟨[18, 7, 1, 4, 17, 9, 14, 3], none⟩, ⟨[9, 3, 10, 11, 18, 9, 6, 11], none⟩, ⟨[4, 11, 14, 15, 8, 9, 13, 5], none⟩),
  (⟨[18, 11, 1, 0, 17, 9, 14, 3], none⟩, ⟨[9, 5, 10, 9, 18, 9, 6, 11], none⟩, ⟨[4, 12, 14, 14, 8, 9, 13, 5], none⟩),
  (⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩, ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩, ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩),
  (⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩, ⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩, ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩),
  (⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩, ⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩, ⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩),
  (⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩, ⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩, ⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩),
  (⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩, ⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩, ⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩),
  (⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩, ⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩, ⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩),
  (⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩, ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩, ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩),
  (⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩, ⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩, ⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩),
  (⟨[14, 11, 12, 16, 12, 9, 10, 7], none⟩, ⟨[7, 5, 16, 7, 16, 9, 4, 13], none⟩, ⟨[3, 12, 17, 13, 7, 9, 12, 6], none⟩),
  (⟨[18, 11, 8, 16, 12, 9, 10, 7], none⟩, ⟨[9, 5, 14, 7, 16, 9, 4, 13], none⟩, ⟨[4, 12, 16, 13, 7, 9, 12, 6], none⟩),
  (⟨[18, 15, 8, 12, 12, 9, 10, 7], none⟩, ⟨[9, 7, 14, 5, 16, 9, 4, 13], none⟩, ⟨[4, 13, 16, 12, 7, 9, 12, 6], none⟩),
  (⟨[14, 7, 13, 0, 13, 9, 10, 7], none⟩, ⟨[7, 3, 16, 9, 16, 9, 4, 13], none⟩, ⟨[3, 11, 17, 14, 7, 9, 12, 6], none⟩),
  (⟨[14, 11, 8, 16, 16, 9, 10, 7], none⟩, ⟨[7, 5, 14, 7, 18, 9, 4, 13], none⟩, ⟨[3, 12, 16, 13, 8, 9, 12, 6], none⟩),
  (⟨[18, 11, 4, 16, 16, 9, 10, 7], none⟩, ⟨[9, 5, 12, 7, 18, 9, 4, 13], none⟩, ⟨[4, 12, 15, 13, 8, 9, 12, 6], none⟩),
  (⟨[18, 15, 4, 12, 16, 9, 10, 7], none⟩, ⟨[9, 7, 12, 5, 18, 9, 4, 13], none⟩, ⟨[4, 13, 15, 12, 8, 9, 12, 6], none⟩),
  (⟨[10, 3, 13, 4, 17, 9, 10, 7], none⟩, ⟨[5, 1, 16, 11, 18, 9, 4, 13], none⟩, ⟨[2, 10, 17, 15, 8, 9, 12, 6], none⟩),
  (⟨[10, 7, 13, 0, 17, 9, 10, 7], none⟩, ⟨[5, 3, 16, 9, 18, 9, 4, 13], none⟩, ⟨[2, 11, 17, 14, 8, 9, 12, 6], none⟩),
  (⟨[18, 3, 5, 4, 17, 9, 10, 7], none⟩, ⟨[9, 1, 12, 11, 18, 9, 4, 13], none⟩, ⟨[4, 10, 15, 15, 8, 9, 12, 6], none⟩),
  (⟨[18, 7, 5, 0, 17, 9, 10, 7], none⟩, ⟨[9, 3, 12, 9, 18, 9, 4, 13], none⟩, ⟨[4, 11, 15, 14, 8, 9, 12, 6], none⟩)
]

def fibre39 : List Word := inverseRows.map (fun r => r.1)

def survivors8 : List Word :=
  [⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩,
   ⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩,
   ⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩,
   ⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩,
   ⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩,
   ⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩,
   ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩,
   ⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩]

theorem fibre_lengths : fibre39.length = 39 ∧ survivors8.length = 8 := by
  decide

private theorem inverse_rows_checked :
    inverseRows.all (fun r =>
      decide (predecessors r.1 = [r.2.1] ∧
        predecessors r.2.1 = [r.2.2])) = true := by
  decide

/-- The 31 rejected rows have no mod11-valid third predecessor.
The eight positive rows are proved by actual witnesses below. -/
private theorem rejected_grandparents_checked :
    inverseRows.all (fun r =>
      if r.1 ∈ survivors8 then true else
        (predecessors r.2.2).all (fun w => decide (V w % 11 ≠ 0))) = true := by
  decide

theorem third_image_fibre_mem (w : Word) (hw : w ∈ fibre39)
    (h : ThirdModElevenImage w) : w ∈ survivors8 := by
  change w ∈ inverseRows.map (fun r => r.1) at hw
  rcases List.mem_map.mp hw with ⟨r, hr, rfl⟩
  by_cases hs : r.1 ∈ survivors8
  · exact hs
  · have hRows : predecessors r.1 = [r.2.1] ∧
        predecessors r.2.1 = [r.2.2] :=
      of_decide_eq_true (List.all_eq_true.mp inverse_rows_checked r hr)
    have hCheck := List.all_eq_true.mp rejected_grandparents_checked r hr
    change (if r.1 ∈ survivors8 then true else
      (predecessors r.2.2).all (fun u => decide (V u % 11 ≠ 0))) = true at hCheck
    rw [if_neg hs] at hCheck
    obtain ⟨w0, w1, w2, h0, hz, h1, h2, he0, he1, he2⟩ := h
    have hm2 := ready_predecessor_mem w2 r.1 h2 he2
    rw [hRows.1] at hm2
    have hw2 : w2 = r.2.1 := List.mem_singleton.mp hm2
    subst w2
    have hm1 := ready_predecessor_mem w1 r.2.1 h1 he1
    rw [hRows.2] at hm1
    have hw1 : w1 = r.2.2 := List.mem_singleton.mp hm1
    subst w1
    have hm0 := ready_predecessor_mem w0 r.2.2 h0 he0
    have hn : V w0 % 11 ≠ 0 :=
      of_decide_eq_true (List.all_eq_true.mp hCheck w0 hm0)
    exact False.elim (hn hz)

theorem survivor_has_third_history (w : Word) (hw : w ∈ survivors8) :
    ThirdModElevenImage w := by
  simp only [survivors8, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩,
      ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩, ⟨[6, 6, 6, 8, 11, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[12, 1, 2, 1, 4, 5, 5], some 10⟩,
      ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩, ⟨[6, 8, 6, 6, 11, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[12, 3, 0, 10, 4, 14, 5], some 10⟩,
      ⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩, ⟨[6, 12, 6, 2, 11, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[13, 0, 2, 1, 4, 5, 14], some 10⟩,
      ⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩, ⟨[8, 8, 4, 6, 11, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[12, 0, 2, 2, 4, 5, 5], some 10⟩,
      ⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩, ⟨[6, 6, 4, 8, 13, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[12, 1, 1, 2, 4, 14, 5], some 10⟩,
      ⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩, ⟨[6, 8, 4, 6, 13, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[13, 0, 1, 2, 4, 5, 5], some 10⟩,
      ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩, ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩, ?_⟩
    decide
  · refine ⟨⟨[13, 1, 0, 2, 4, 14, 5], some 10⟩,
      ⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩, ⟨[8, 10, 2, 4, 13, 9, 0, 13], none⟩, ?_⟩
    decide

theorem third_image_fibre_iff (w : Word) (hw : w ∈ fibre39) :
    ThirdModElevenImage w ↔ w ∈ survivors8 :=
  ⟨third_image_fibre_mem w hw, survivor_has_third_history w⟩

private theorem fibre_startup_disjoint :
    fibre39.all (fun w => decide (w ∉ startupEight)) = true := by
  decide

theorem history_domain_fibre_iff (w : Word) (hw : w ∈ fibre39) :
    ThirdHistoryDomain w ↔ w ∈ survivors8 := by
  constructor
  · intro h
    rcases h with hs | ht
    · have hn : w ∉ startupEight :=
        of_decide_eq_true (List.all_eq_true.mp fibre_startup_disjoint w hw)
      exact False.elim (hn hs)
    · exact third_image_fibre_mem w hw ht
  · intro h
    exact Or.inr (survivor_has_third_history w h)

/-- Conditional only on membership in the displayed finite candidate
list. All-time membership in the causal domain is inherited unchanged. -/
theorem literal196_fibre_restriction (k : Nat)
    (hw : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ fibre39) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ survivors8 :=
  (history_domain_fibre_iff _ hw).mp (history_domain_literal_all_times k)

theorem canonical_fibre_restriction
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 8 ≤ k)
    (hw : foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ fibre39) :
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ survivors8 :=
  third_image_fibre_mem _ hw (canonical_after_eight d q L k hCan hRep hk)


/-- The existing full-value modular source condition, with its complete
original admissibility representation retained. -/
abbrev ModElevenReady (w : Word) : Prop :=
  Ready w ∧ V w % 11 = 0

theorem mod_eleven_ready_step (w : Word) (h : ModElevenReady w) :
    ModElevenReady (stepWord w) := by
  refine ⟨?_, ?_⟩
  · exact P196.OriginalArithmeticGuard.ready_foldPrefix
      (NormalizationBridge.admissible_next _ _ (ready_admissible h.1))
  · rw [P196.OriginalArithmeticGuard.value_stepWord w h.1]
    exact Nat.mod_eq_zero_of_dvd
      (AstraModular.step_preserves_dvd11 _ (Nat.dvd_of_mod_eq_zero h.2))

/-- Finite candidates are filtered by the actual Ready and stepWord
conditions. Thus completeness does not assume enumerator soundness. -/
def validPredecessors (w : Word) : List Word :=
  (predecessors w).filter (fun p =>
    decide (ModElevenReady p ∧ stepWord p = w))

theorem valid_predecessors_exact (p w : Word) :
    p ∈ validPredecessors w ↔ ModElevenReady p ∧ stepWord p = w := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr
      ⟨ready_predecessor_mem p w h.1.1 h.2, decide_eq_true h⟩

/-- Every adjacent pair in a witness is the SAME actual original step.
The source modular condition is retained at every predecessor layer. -/
def ModElevenHistory : Nat → Word → Prop
  | 0, w => ModElevenReady w
  | n + 1, w =>
      ∃ p : Word, ModElevenReady p ∧ stepWord p = w ∧
        ModElevenHistory n p

def historyCheck : Nat → Word → Bool
  | 0, w => decide (ModElevenReady w)
  | n + 1, w => (validPredecessors w).any (fun p => historyCheck n p)

/-- Exact finite history semantics at every depth and every word.
No globally complete sparse state bank is assumed. -/
theorem history_check_exact (n : Nat) (w : Word) :
    historyCheck n w = true ↔ ModElevenHistory n w := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro h
      exact of_decide_eq_true h
    · intro h
      exact decide_eq_true h
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp h
      have hv := (valid_predecessors_exact p w).mp hp
      exact ⟨p, hv.1, hv.2, (ih p).mp hc⟩
    · rintro ⟨p, hp, he, hn⟩
      exact List.any_eq_true.mpr
        ⟨p, (valid_predecessors_exact p w).mpr ⟨hp, he⟩,
          (ih p).mpr hn⟩

theorem history_ready (n : Nat) (w : Word) (h : ModElevenHistory n w) :
    ModElevenReady w := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨p, hp, he, _⟩ := h
    rw [← he]
    exact mod_eleven_ready_step p hp

theorem history_forward_closed (n : Nat) (w : Word)
    (h : ModElevenHistory n w) :
    ModElevenHistory n (stepWord w) := by
  induction n generalizing w with
  | zero => exact mod_eleven_ready_step w h
  | succ n ih =>
    obtain ⟨p, hp, he, hn⟩ := h
    have hw : ModElevenReady w := by
      rw [← he]
      exact mod_eleven_ready_step p hp
    have hh : ModElevenHistory n w := by
      rw [← he]
      exact ih p hn
    exact ⟨w, hw, rfl, hh⟩

theorem history_original_forward_closed (n L : Nat) (q : Nat → Nat)
    (ha : Admissible L q)
    (h : ModElevenHistory n (foldPrefix L q)) :
    ModElevenHistory n
      (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  have hs := history_forward_closed n (foldPrefix L q) h
  simpa only [P196.OriginalArithmeticGuard.stepWord_foldPrefix ha] using hs

theorem history_supplies_third (n : Nat) (w : Word)
    (h : ModElevenHistory (n + 3) w) : ThirdModElevenImage w := by
  obtain ⟨p2, hp2, he2, h2⟩ := h
  obtain ⟨p1, hp1, he1, h1⟩ := h2
  obtain ⟨p0, hp0, he0, _⟩ := h1
  exact ⟨p0, p1, p2, hp0.1, hp0.2, hp1.1, hp2.1, he0, he1, he2⟩

/-- The saved H3 classification reduces this check to its eight exact
survivors. No computation over the rejected 31 rows is repeated here. -/
private theorem survivor_ten_checked :
    survivors8.all (fun w =>
      decide (historyCheck 10 w = decide (w = actualTarget))) = true := by
  decide

theorem actual_has_ten_history : ModElevenHistory 10 actualTarget := by
  have hm : actualTarget ∈ survivors8 := by decide
  have hc : historyCheck 10 actualTarget =
      decide (actualTarget = actualTarget) :=
    of_decide_eq_true (List.all_eq_true.mp survivor_ten_checked actualTarget hm)
  apply (history_check_exact 10 actualTarget).mp
  exact hc.trans (by decide)

theorem history_ten_fibre_iff (w : Word) (hw : w ∈ fibre39) :
    ModElevenHistory 10 w ↔ w = actualTarget := by
  constructor
  · intro h
    have hs : w ∈ survivors8 :=
      third_image_fibre_mem w hw (history_supplies_third 7 w h)
    have hc : historyCheck 10 w = decide (w = actualTarget) :=
      of_decide_eq_true (List.all_eq_true.mp survivor_ten_checked w hs)
    have ht : historyCheck 10 w = true := (history_check_exact 10 w).mpr h
    exact of_decide_eq_true (hc.symm.trans ht)
  · intro he
    rw [he]
    exact actual_has_ten_history

/-- The accepted stage-five arithmetic invariant supplies the SAME
source at k-n. Every intermediate state is from the canonical orbit. -/
theorem canonical_history_after
    (d q : Nat → Nat) (L n k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i)
    (hk : 5 + n ≤ k) :
    ModElevenHistory n
      (foldPrefix (iterPairs q L k).1 (iterPairs q L k).2) := by
  have ha : Admissible L q := NormalizationBridge.admissible_congr
    L (columnSum d L) q
    (NormalizationBridge.canonical_admissible 196 d L hCan) hRep
  let w : Nat → Word := fun j =>
    foldPrefix (iterPairs q L j).1 (iterPairs q L j).2
  have hReady : ∀ j, Ready (w j) := fun j =>
    P196.OriginalArithmeticGuard.ready_foldPrefix
      (CarryHistory.iterPairs_admissible q L j ha)
  have hStep : ∀ j, stepWord (w j) = w (j + 1) := fun j =>
    P196.OriginalArithmeticGuard.stepWord_foldPrefix
      (CarryHistory.iterPairs_admissible q L j ha)
  induction n generalizing k with
  | zero =>
    change ModElevenReady (w k)
    refine ⟨hReady k, ?_⟩
    change V (foldPrefix (iterPairs q L k).1 (iterPairs q L k).2) % 11 = 0
    rw [P196.OriginalArithmeticGuard.V_foldPrefix
      (CarryHistory.iterPairs_admissible q L k ha)]
    exact original196_source_mod11_after_five d q L k hCan hRep (by omega)
  | succ n ih =>
    have hp : ModElevenHistory n (w (k - 1)) := ih (k - 1) (by omega)
    refine ⟨w (k - 1), history_ready n _ hp, ?_, hp⟩
    have hi : (k - 1) + 1 = k := by omega
    simpa only [hi] using hStep (k - 1)

theorem literal_history_after (n k : Nat) (hk : 5 + n ≤ k) :
    ModElevenHistory n
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) :=
  canonical_history_after DecimalWidthGrowth.digits196 seed196Columns 3 n k
    seed196_canonical (fun _ _ => rfl) hk


/-- Exact stages zero through fourteen of the original seed trajectory. -/
def startupFifteen : List Word :=
  [⟨[7], some 18⟩,
   ⟨[15], some 16⟩,
   ⟨[6, 13], none⟩,
   ⟨[13, 7], none⟩,
   ⟨[4, 11], some 14⟩,
   ⟨[9, 3], some 10⟩,
   ⟨[18, 7], some 0⟩,
   ⟨[9, 16, 7], none⟩,
   ⟨[10, 6, 14], some 14⟩,
   ⟨[1, 7, 11, 10], none⟩,
   ⟨[2, 15, 3, 2], none⟩,
   ⟨[5, 10, 7, 4], none⟩,
   ⟨[11, 0, 15, 8], none⟩,
   ⟨[2, 2, 6, 14], some 16⟩,
   ⟨[4, 4, 13, 9], some 14⟩]

def TenthHistoryDomain (w : Word) : Prop :=
  w ∈ startupFifteen ∨ ModElevenHistory 10 w

private theorem startup_fifteen_checked :
    ∀ i : Fin 15,
      foldPrefix (iterPairs seed196Columns 3 i.val).1
        (iterPairs seed196Columns 3 i.val).2 ∈ startupFifteen := by
  decide

private theorem startup_fifteen_next (w : Word) (hw : w ∈ startupFifteen) :
    stepWord w ∈ startupFifteen ∨
      stepWord w =
        foldPrefix (iterPairs seed196Columns 3 15).1
          (iterPairs seed196Columns 3 15).2 := by
  simp only [startupFifteen, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)

theorem tenth_domain_forward_closed (w : Word) (h : TenthHistoryDomain w) :
    TenthHistoryDomain (stepWord w) := by
  rcases h with hs | hh
  · rcases startup_fifteen_next w hs with hn | he
    · exact Or.inl hn
    · apply Or.inr
      rw [he]
      exact literal_history_after 10 15 (by decide)
  · exact Or.inr (history_forward_closed 10 w hh)

theorem tenth_domain_original_closed (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (h : TenthHistoryDomain (foldPrefix L q)) :
    TenthHistoryDomain
      (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  have hs := tenth_domain_forward_closed (foldPrefix L q) h
  simpa only [P196.OriginalArithmeticGuard.stepWord_foldPrefix ha] using hs

theorem tenth_domain_literal_all_times (k : Nat) :
    TenthHistoryDomain
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) := by
  by_cases hk : 15 ≤ k
  · exact Or.inr (literal_history_after 10 k hk)
  · exact Or.inl (startup_fifteen_checked ⟨k, by omega⟩)

private theorem fibre_fifteen_startup_disjoint :
    fibre39.all (fun w => decide (w ∉ startupFifteen)) = true := by
  decide

theorem tenth_domain_fibre_singleton (w : Word) (hw : w ∈ fibre39) :
    TenthHistoryDomain w ↔ w = actualTarget := by
  constructor
  · rintro (hs | hh)
    · have hn : w ∉ startupFifteen :=
        of_decide_eq_true (List.all_eq_true.mp fibre_fifteen_startup_disjoint w hw)
      exact False.elim (hn hs)
    · exact (history_ten_fibre_iff w hw).mp hh
  · intro he
    exact Or.inr ((history_ten_fibre_iff w hw).mpr he)

theorem literal196_fibre_unique (k : Nat)
    (hw : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ fibre39) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 = actualTarget :=
  (tenth_domain_fibre_singleton _ hw).mp (tenth_domain_literal_all_times k)

theorem canonical_fibre_unique
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 15 ≤ k)
    (hw : foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ fibre39) :
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 = actualTarget :=
  (history_ten_fibre_iff _ hw).mp
    (canonical_history_after d q L 10 k hCan hRep hk)

#print axioms fibre_lengths
#print axioms third_image_fibre_mem
#print axioms survivor_has_third_history
#print axioms third_image_fibre_iff
#print axioms history_domain_fibre_iff
#print axioms literal196_fibre_restriction
#print axioms canonical_fibre_restriction

#print axioms mod_eleven_ready_step
#print axioms valid_predecessors_exact
#print axioms history_check_exact
#print axioms history_forward_closed
#print axioms history_original_forward_closed
#print axioms history_supplies_third
#print axioms actual_has_ten_history
#print axioms history_ten_fibre_iff
#print axioms canonical_history_after
#print axioms literal_history_after
#print axioms tenth_domain_original_closed
#print axioms tenth_domain_literal_all_times
#print axioms tenth_domain_fibre_singleton
#print axioms literal196_fibre_unique
#print axioms canonical_fibre_unique

end P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
