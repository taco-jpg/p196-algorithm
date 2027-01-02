import P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01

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


private theorem h3_grandparent_row_20 :
    (if (⟨[12, 12, 12, 17, 2, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 3, 3, 4, 5, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_20

private theorem h3_grandparent_row_21 :
    (if (⟨[12, 16, 12, 13, 2, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 4, 3, 3, 5, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_21

private theorem h3_grandparent_row_22 :
    (if (⟨[13, 4, 13, 5, 2, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 6, 3, 1, 5, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_22

private theorem h3_grandparent_row_23 :
    (if (⟨[16, 16, 8, 13, 2, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 4, 2, 3, 5, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_23

private theorem h3_grandparent_row_24 :
    (if (⟨[12, 12, 8, 17, 6, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 3, 2, 4, 6, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_24

private theorem h3_grandparent_row_25 :
    (if (⟨[12, 16, 8, 13, 6, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 4, 2, 3, 6, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_25

private theorem h3_grandparent_row_26 :
    (if (⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_26

private theorem h3_grandparent_row_27 :
    (if (⟨[17, 0, 5, 9, 6, 9, 2, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 5, 1, 2, 6, 9, 10, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_27

private theorem h3_grandparent_row_28 :
    (if (⟨[14, 11, 12, 16, 12, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 12, 17, 13, 7, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_28

private theorem h3_grandparent_row_29 :
    (if (⟨[18, 11, 8, 16, 12, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 12, 16, 13, 7, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_29

private theorem h3_grandparent_row_30 :
    (if (⟨[18, 15, 8, 12, 12, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 13, 16, 12, 7, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_30

private theorem h3_grandparent_row_31 :
    (if (⟨[14, 7, 13, 0, 13, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 11, 17, 14, 7, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_31

private theorem h3_grandparent_row_32 :
    (if (⟨[14, 11, 8, 16, 16, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[3, 12, 16, 13, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_32

private theorem h3_grandparent_row_33 :
    (if (⟨[18, 11, 4, 16, 16, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 12, 15, 13, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_33

private theorem h3_grandparent_row_34 :
    (if (⟨[18, 15, 4, 12, 16, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 13, 15, 12, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_34

private theorem h3_grandparent_row_35 :
    (if (⟨[10, 3, 13, 4, 17, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[2, 10, 17, 15, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_35

private theorem h3_grandparent_row_36 :
    (if (⟨[10, 7, 13, 0, 17, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[2, 11, 17, 14, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_36

private theorem h3_grandparent_row_37 :
    (if (⟨[18, 3, 5, 4, 17, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 10, 15, 15, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_37

private theorem h3_grandparent_row_38 :
    (if (⟨[18, 7, 5, 0, 17, 9, 10, 7], none⟩ : Word) ∈ survivors8 then true else
      (predecessors ⟨[4, 11, 15, 14, 8, 9, 12, 6], none⟩).all
        (fun p => decide (V p % 11 ≠ 0))) = true := by
  decide +kernel

#check h3_grandparent_row_38

private theorem inverse_rows_checked :
    inverseRows.all (fun r =>
      decide (predecessors r.1 = [r.2.1] ∧
        predecessors r.2.1 = [r.2.2])) = true := by
  apply List.all_eq_true.mpr
  intro r hmem
  simp only [inverseRows, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decide_eq_true h3_inverse_row_00
  · exact decide_eq_true h3_inverse_row_01
  · exact decide_eq_true h3_inverse_row_02
  · exact decide_eq_true h3_inverse_row_03
  · exact decide_eq_true h3_inverse_row_04
  · exact decide_eq_true h3_inverse_row_05
  · exact decide_eq_true h3_inverse_row_06
  · exact decide_eq_true h3_inverse_row_07
  · exact decide_eq_true h3_inverse_row_08
  · exact decide_eq_true h3_inverse_row_09
  · exact decide_eq_true h3_inverse_row_10
  · exact decide_eq_true h3_inverse_row_11
  · exact decide_eq_true h3_inverse_row_12
  · exact decide_eq_true h3_inverse_row_13
  · exact decide_eq_true h3_inverse_row_14
  · exact decide_eq_true h3_inverse_row_15
  · exact decide_eq_true h3_inverse_row_16
  · exact decide_eq_true h3_inverse_row_17
  · exact decide_eq_true h3_inverse_row_18
  · exact decide_eq_true h3_inverse_row_19
  · exact decide_eq_true h3_inverse_row_20
  · exact decide_eq_true h3_inverse_row_21
  · exact decide_eq_true h3_inverse_row_22
  · exact decide_eq_true h3_inverse_row_23
  · exact decide_eq_true h3_inverse_row_24
  · exact decide_eq_true h3_inverse_row_25
  · exact decide_eq_true h3_inverse_row_26
  · exact decide_eq_true h3_inverse_row_27
  · exact decide_eq_true h3_inverse_row_28
  · exact decide_eq_true h3_inverse_row_29
  · exact decide_eq_true h3_inverse_row_30
  · exact decide_eq_true h3_inverse_row_31
  · exact decide_eq_true h3_inverse_row_32
  · exact decide_eq_true h3_inverse_row_33
  · exact decide_eq_true h3_inverse_row_34
  · exact decide_eq_true h3_inverse_row_35
  · exact decide_eq_true h3_inverse_row_36
  · exact decide_eq_true h3_inverse_row_37
  · exact decide_eq_true h3_inverse_row_38

#check inverse_rows_checked

/-- The 31 rejected rows have no mod11-valid third predecessor.
The eight positive rows are proved by actual witnesses below. -/
private theorem rejected_grandparents_checked :
    inverseRows.all (fun r =>
      if r.1 ∈ survivors8 then true else
        (predecessors r.2.2).all (fun w => decide (V w % 11 ≠ 0))) = true := by
  apply List.all_eq_true.mpr
  intro r hmem
  simp only [inverseRows, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3_grandparent_row_00
  · exact h3_grandparent_row_01
  · exact h3_grandparent_row_02
  · exact h3_grandparent_row_03
  · exact h3_grandparent_row_04
  · exact h3_grandparent_row_05
  · exact h3_grandparent_row_06
  · exact h3_grandparent_row_07
  · exact h3_grandparent_row_08
  · exact h3_grandparent_row_09
  · exact h3_grandparent_row_10
  · exact h3_grandparent_row_11
  · exact h3_grandparent_row_12
  · exact h3_grandparent_row_13
  · exact h3_grandparent_row_14
  · exact h3_grandparent_row_15
  · exact h3_grandparent_row_16
  · exact h3_grandparent_row_17
  · exact h3_grandparent_row_18
  · exact h3_grandparent_row_19
  · exact h3_grandparent_row_20
  · exact h3_grandparent_row_21
  · exact h3_grandparent_row_22
  · exact h3_grandparent_row_23
  · exact h3_grandparent_row_24
  · exact h3_grandparent_row_25
  · exact h3_grandparent_row_26
  · exact h3_grandparent_row_27
  · exact h3_grandparent_row_28
  · exact h3_grandparent_row_29
  · exact h3_grandparent_row_30
  · exact h3_grandparent_row_31
  · exact h3_grandparent_row_32
  · exact h3_grandparent_row_33
  · exact h3_grandparent_row_34
  · exact h3_grandparent_row_35
  · exact h3_grandparent_row_36
  · exact h3_grandparent_row_37
  · exact h3_grandparent_row_38

#check rejected_grandparents_checked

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
    have hm1 := ready_predecessor_mem w1 r.2.1 h1 (he1.trans hw2)
    rw [hRows.2] at hm1
    have hw1 : w1 = r.2.2 := List.mem_singleton.mp hm1
    have hm0 := ready_predecessor_mem w0 r.2.2 h0 (he0.trans hw1)
    have hn : V w0 % 11 ≠ 0 :=
      of_decide_eq_true (List.all_eq_true.mp hCheck w0 hm0)
    exact False.elim (hn hz)

#check third_image_fibre_mem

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

#check survivor_has_third_history

theorem third_image_fibre_iff (w : Word) (hw : w ∈ fibre39) :
    ThirdModElevenImage w ↔ w ∈ survivors8 :=
  ⟨third_image_fibre_mem w hw, survivor_has_third_history w⟩

#check third_image_fibre_iff

private theorem fibre_startup_disjoint :
    fibre39.all (fun w => decide (w ∉ startupEight)) = true := by
  decide

#check fibre_startup_disjoint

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

#check history_domain_fibre_iff

/-- Conditional only on membership in the displayed finite candidate
list. All-time membership in the causal domain is inherited unchanged. -/
theorem literal196_fibre_restriction (k : Nat)
    (hw : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ fibre39) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ survivors8 :=
  (history_domain_fibre_iff _ hw).mp (history_domain_literal_all_times k)

#check literal196_fibre_restriction

theorem canonical_fibre_restriction
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 8 ≤ k)
    (hw : foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ fibre39) :
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ survivors8 :=
  third_image_fibre_mem _ hw (canonical_after_eight d q L k hCan hRep hk)

#check canonical_fibre_restriction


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

#check mod_eleven_ready_step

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

#check valid_predecessors_exact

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
    change decide (ModElevenReady w) = true ↔ ModElevenReady w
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

#check history_check_exact

theorem history_ready (n : Nat) (w : Word) (h : ModElevenHistory n w) :
    ModElevenReady w := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨p, hp, he, _⟩ := h
    rw [← he]
    exact mod_eleven_ready_step p hp

#check history_ready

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

#check history_forward_closed

theorem history_original_forward_closed (n L : Nat) (q : Nat → Nat)
    (ha : Admissible L q)
    (h : ModElevenHistory n (foldPrefix L q)) :
    ModElevenHistory n
      (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  have hs := history_forward_closed n (foldPrefix L q) h
  simpa only [P196.OriginalArithmeticGuard.stepWord_foldPrefix ha] using hs

#check history_original_forward_closed

theorem history_supplies_third (n : Nat) (w : Word)
    (h : ModElevenHistory (n + 3) w) : ThirdModElevenImage w := by
  obtain ⟨p2, hp2, he2, h2⟩ := h
  obtain ⟨p1, hp1, he1, h1⟩ := h2
  obtain ⟨p0, hp0, he0, _⟩ := h1
  exact ⟨p0, p1, p2, hp0.1, hp0.2, hp1.1, hp2.1, he0, he1, he2⟩

#check history_supplies_third

/- Each finite certificate reduces only one predecessor layer.
The depth-ten conclusion is assembled from opaque proved rows. -/
theorem h10_false_from_parent_cover
    (n : Nat) (w : Word) (ps : List Word)
    (hcover : (predecessors w).all
      (fun p => decide (V p % 11 = 0 → p ∈ ps)) = true)
    (hchildren : ∀ p, p ∈ ps → historyCheck n p = false) :
    historyCheck (n + 1) w = false := by
  cases h : historyCheck (n + 1) w with
  | false => rfl
  | true =>
    change (validPredecessors w).any (fun p => historyCheck n p) = true at h
    obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp h
    have hv := (valid_predecessors_exact p w).mp hp
    have hm : p ∈ predecessors w := (List.mem_filter.mp hp).1
    have himp : V p % 11 = 0 → p ∈ ps :=
      of_decide_eq_true (List.all_eq_true.mp hcover p hm)
    have hf : historyCheck n p = false := hchildren p (himp hv.1.2)
    have hbad : false = true := hf.symm.trans hc
    cases hbad

#check h10_false_from_parent_cover

theorem h10_true_from_parent
    (n : Nat) (p w : Word) (hp : ModElevenReady p)
    (he : stepWord p = w) (hh : historyCheck n p = true) :
    historyCheck (n + 1) w = true := by
  change (validPredecessors w).any (fun v => historyCheck n v) = true
  exact List.any_eq_true.mpr
    ⟨p, (valid_predecessors_exact p w).mpr ⟨hp, he⟩, hh⟩

#check h10_true_from_parent

theorem h10_parent_cover_000 :
    (predecessors ⟨[12, 0, 3, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_000

theorem h10_parent_cover_001 :
    (predecessors ⟨[12, 0, 3, 1, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_001

theorem h10_parent_cover_002 :
    (predecessors ⟨[3, 0, 0, 15, 7, 13, 8], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_002

theorem h10_parent_cover_003 :
    (predecessors ⟨[6, 0, 1, 10, 16, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 0, 15, 7, 13, 8], some 2⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_003

theorem h10_parent_cover_004 :
    (predecessors ⟨[12, 0, 3, 1, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 1, 10, 16, 6, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_004

theorem h10_parent_cover_005 :
    (predecessors ⟨[6, 0, 1, 15, 6, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_005

theorem h10_parent_cover_006 :
    (predecessors ⟨[12, 0, 3, 10, 13, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 1, 15, 6, 2, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_006

theorem h10_parent_cover_007 :
    (predecessors ⟨[12, 0, 12, 1, 4, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_007

theorem h10_parent_cover_008 :
    (predecessors ⟨[3, 0, 3, 0, 6, 3, 8], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_008

theorem h10_parent_cover_009 :
    (predecessors ⟨[6, 0, 6, 0, 12, 6, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 3, 0, 6, 3, 8], some 12⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_009

theorem h10_parent_cover_010 :
    (predecessors ⟨[12, 0, 12, 1, 4, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 0, 12, 6, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_010

theorem h10_parent_cover_011 :
    (predecessors ⟨[3, 0, 3, 0, 8, 8, 6], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_011

theorem h10_parent_cover_012 :
    (predecessors ⟨[6, 0, 6, 0, 16, 16, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 0, 3, 0, 8, 8, 6], some 2⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_012

theorem h10_parent_cover_013 :
    (predecessors ⟨[12, 0, 12, 1, 13, 14, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 0, 16, 16, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_013

theorem h10_parent_cover_014 :
    (predecessors ⟨[6, 0, 6, 5, 2, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_014

theorem h10_parent_cover_015 :
    (predecessors ⟨[12, 0, 12, 10, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 5, 2, 2, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_015

theorem h10_parent_cover_016 :
    (predecessors ⟨[6, 0, 6, 5, 6, 12, 12], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_016

theorem h10_parent_cover_017 :
    (predecessors ⟨[12, 0, 12, 10, 13, 5, 5], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 0, 6, 5, 6, 12, 12], some 4⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_017

theorem h10_parent_cover_018 :
    (predecessors ⟨[12, 0, 12, 10, 13, 14, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_018

theorem h10_parent_cover_019 :
    (predecessors ⟨[3, 2, 8, 0, 1, 1, 8], some 12⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_019

theorem h10_parent_cover_020 :
    (predecessors ⟨[6, 4, 16, 0, 2, 2, 17], some 4⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[3, 2, 8, 0, 1, 1, 8], some 12⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_020

theorem h10_parent_cover_021 :
    (predecessors ⟨[12, 9, 12, 1, 4, 5, 14], some 10⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([⟨[6, 4, 16, 0, 2, 2, 17], some 4⟩] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_021

theorem h10_parent_cover_022 :
    (predecessors ⟨[3, 2, 8, 0, 3, 6, 6], some 2⟩).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

#check h10_parent_cover_022

end P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
