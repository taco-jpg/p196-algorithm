import Lean.Elab.Command
import P196.OriginalCountObserver.HistoryTenBadSingleton
import P196.OriginalCountObserver.FirstHit89QuietGapFamily

/-!
The entire counted full-raw signature cell of every quiet-gap family word
consists of original Bad words in the Ready domain.

The accepted Safe523 coordinate and its accepted product projection are reused
through exact private-name aliases. Its 39-state backward invariant is checked
in seventeen bounded blocks of 32 states and the original 19 input symbols.
No determinized observer index or weighted state bank is evaluated.

The final two statements address the proposed complement language itself:
each family cell has a genuine non-Bad original predecessor outside every
family cell, so excluding exactly these cells is not forward closed.
No literal196 reachability, global safety, or singleton claim is made.
-/
namespace P196.OriginalCountObserver.QuietGapSignatureBadCell

open Lean Elab Command
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FirstHit89QuietGapFamily
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

elab "use_bad_singleton_coordinate " ids:ident* : command => do
  for id in ids do
    let nm := Lean.mkPrivateNameCore
      `P196.OriginalCountObserver.HistoryTenBadSingleton
      (`P196.OriginalCountObserver.HistoryTenBadSingleton ++ id.getId)
    let _ ← Lean.getConstInfo nm
    modifyScope fun scope =>
      { scope with openDecls := OpenDecl.explicit id.getId nm :: scope.openDecls }

use_bad_singleton_coordinate safeObserver full_base_refines_safe ready_pair_bound

private def safeFamilyRegion (q : Fin 523) : Prop :=
  q.val ∈ ([0, 2, 3, 4, 5, 6, 7, 8, 9, 19, 20, 21, 22, 23, 24, 32, 35, 36, 37, 38, 39, 40, 50, 52, 54, 56, 99, 100, 101, 102, 124, 125, 128, 130, 132, 134, 290, 291, 294] : List Nat)

private def segmentState (block : Nat) (i : Fin 32) : Fin 523 :=
  ⟨(32 * block + i.val) % 523, Nat.mod_lt _ (by decide)⟩

private theorem safe_step_block_0 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 0 i) x.val) →
        safeFamilyRegion (segmentState 0 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_1 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 1 i) x.val) →
        safeFamilyRegion (segmentState 1 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_2 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 2 i) x.val) →
        safeFamilyRegion (segmentState 2 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_3 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 3 i) x.val) →
        safeFamilyRegion (segmentState 3 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_4 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 4 i) x.val) →
        safeFamilyRegion (segmentState 4 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_5 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 5 i) x.val) →
        safeFamilyRegion (segmentState 5 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_6 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 6 i) x.val) →
        safeFamilyRegion (segmentState 6 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_7 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 7 i) x.val) →
        safeFamilyRegion (segmentState 7 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_8 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 8 i) x.val) →
        safeFamilyRegion (segmentState 8 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_9 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 9 i) x.val) →
        safeFamilyRegion (segmentState 9 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_10 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 10 i) x.val) →
        safeFamilyRegion (segmentState 10 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_11 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 11 i) x.val) →
        safeFamilyRegion (segmentState 11 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_12 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 12 i) x.val) →
        safeFamilyRegion (segmentState 12 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_13 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 13 i) x.val) →
        safeFamilyRegion (segmentState 13 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_14 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 14 i) x.val) →
        safeFamilyRegion (segmentState 14 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_15 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 15 i) x.val) →
        safeFamilyRegion (segmentState 15 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_block_16 :
    ∀ (i : Fin 32) (x : Fin 19),
      safeFamilyRegion (safeObserver.step (segmentState 16 i) x.val) →
        safeFamilyRegion (segmentState 16 i) ∧ x.val ≤ 9 := by
  unfold safeFamilyRegion segmentState
  decide +kernel

private theorem safe_step_checked (q : Fin 523) (x : Fin 19)
    (h : safeFamilyRegion (safeObserver.step q x.val)) :
    safeFamilyRegion q ∧ x.val ≤ 9 := by
  have hq : q.val < 523 := q.isLt
  by_cases h0 : q.val < 32
  · let i : Fin 32 := ⟨q.val, by omega⟩
    have he : segmentState 0 i = q := by
      apply Fin.ext
      change (32 * 0 + q.val) % 523 = q.val
      omega
    have hs := safe_step_block_0 i x
    rw [he] at hs
    exact hs h
  by_cases h1 : q.val < 64
  · let i : Fin 32 := ⟨q.val - 32, by omega⟩
    have he : segmentState 1 i = q := by
      apply Fin.ext
      change (32 * 1 + (q.val - 32)) % 523 = q.val
      omega
    have hs := safe_step_block_1 i x
    rw [he] at hs
    exact hs h
  by_cases h2 : q.val < 96
  · let i : Fin 32 := ⟨q.val - 64, by omega⟩
    have he : segmentState 2 i = q := by
      apply Fin.ext
      change (32 * 2 + (q.val - 64)) % 523 = q.val
      omega
    have hs := safe_step_block_2 i x
    rw [he] at hs
    exact hs h
  by_cases h3 : q.val < 128
  · let i : Fin 32 := ⟨q.val - 96, by omega⟩
    have he : segmentState 3 i = q := by
      apply Fin.ext
      change (32 * 3 + (q.val - 96)) % 523 = q.val
      omega
    have hs := safe_step_block_3 i x
    rw [he] at hs
    exact hs h
  by_cases h4 : q.val < 160
  · let i : Fin 32 := ⟨q.val - 128, by omega⟩
    have he : segmentState 4 i = q := by
      apply Fin.ext
      change (32 * 4 + (q.val - 128)) % 523 = q.val
      omega
    have hs := safe_step_block_4 i x
    rw [he] at hs
    exact hs h
  by_cases h5 : q.val < 192
  · let i : Fin 32 := ⟨q.val - 160, by omega⟩
    have he : segmentState 5 i = q := by
      apply Fin.ext
      change (32 * 5 + (q.val - 160)) % 523 = q.val
      omega
    have hs := safe_step_block_5 i x
    rw [he] at hs
    exact hs h
  by_cases h6 : q.val < 224
  · let i : Fin 32 := ⟨q.val - 192, by omega⟩
    have he : segmentState 6 i = q := by
      apply Fin.ext
      change (32 * 6 + (q.val - 192)) % 523 = q.val
      omega
    have hs := safe_step_block_6 i x
    rw [he] at hs
    exact hs h
  by_cases h7 : q.val < 256
  · let i : Fin 32 := ⟨q.val - 224, by omega⟩
    have he : segmentState 7 i = q := by
      apply Fin.ext
      change (32 * 7 + (q.val - 224)) % 523 = q.val
      omega
    have hs := safe_step_block_7 i x
    rw [he] at hs
    exact hs h
  by_cases h8 : q.val < 288
  · let i : Fin 32 := ⟨q.val - 256, by omega⟩
    have he : segmentState 8 i = q := by
      apply Fin.ext
      change (32 * 8 + (q.val - 256)) % 523 = q.val
      omega
    have hs := safe_step_block_8 i x
    rw [he] at hs
    exact hs h
  by_cases h9 : q.val < 320
  · let i : Fin 32 := ⟨q.val - 288, by omega⟩
    have he : segmentState 9 i = q := by
      apply Fin.ext
      change (32 * 9 + (q.val - 288)) % 523 = q.val
      omega
    have hs := safe_step_block_9 i x
    rw [he] at hs
    exact hs h
  by_cases h10 : q.val < 352
  · let i : Fin 32 := ⟨q.val - 320, by omega⟩
    have he : segmentState 10 i = q := by
      apply Fin.ext
      change (32 * 10 + (q.val - 320)) % 523 = q.val
      omega
    have hs := safe_step_block_10 i x
    rw [he] at hs
    exact hs h
  by_cases h11 : q.val < 384
  · let i : Fin 32 := ⟨q.val - 352, by omega⟩
    have he : segmentState 11 i = q := by
      apply Fin.ext
      change (32 * 11 + (q.val - 352)) % 523 = q.val
      omega
    have hs := safe_step_block_11 i x
    rw [he] at hs
    exact hs h
  by_cases h12 : q.val < 416
  · let i : Fin 32 := ⟨q.val - 384, by omega⟩
    have he : segmentState 12 i = q := by
      apply Fin.ext
      change (32 * 12 + (q.val - 384)) % 523 = q.val
      omega
    have hs := safe_step_block_12 i x
    rw [he] at hs
    exact hs h
  by_cases h13 : q.val < 448
  · let i : Fin 32 := ⟨q.val - 416, by omega⟩
    have he : segmentState 13 i = q := by
      apply Fin.ext
      change (32 * 13 + (q.val - 416)) % 523 = q.val
      omega
    have hs := safe_step_block_13 i x
    rw [he] at hs
    exact hs h
  by_cases h14 : q.val < 480
  · let i : Fin 32 := ⟨q.val - 448, by omega⟩
    have he : segmentState 14 i = q := by
      apply Fin.ext
      change (32 * 14 + (q.val - 448)) % 523 = q.val
      omega
    have hs := safe_step_block_14 i x
    rw [he] at hs
    exact hs h
  by_cases h15 : q.val < 512
  · let i : Fin 32 := ⟨q.val - 480, by omega⟩
    have he : segmentState 15 i = q := by
      apply Fin.ext
      change (32 * 15 + (q.val - 480)) % 523 = q.val
      omega
    have hs := safe_step_block_15 i x
    rw [he] at hs
    exact hs h
  let i : Fin 32 := ⟨q.val - 512, by omega⟩
  have he : segmentState 16 i = q := by
    apply Fin.ext
    change (32 * 16 + (q.val - 512)) % 523 = q.val
    omega
  have hs := safe_step_block_16 i x
  rw [he] at hs
  exact hs h

private theorem safe_run_small (xs : List Nat) (a : Fin 523)
    (hxs : ∀ x, x ∈ xs → x ≤ 18)
    (hend : safeFamilyRegion (safeObserver.run a xs)) :
    safeFamilyRegion a ∧ ∀ x, x ∈ xs → x ≤ 9 := by
  induction xs generalizing a with
  | nil => exact ⟨hend, by simp⟩
  | cons x xs ih =>
    have hx : x ≤ 18 := hxs x List.mem_cons_self
    have ht : ∀ y, y ∈ xs → y ≤ 18 :=
      fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have hh := ih (safeObserver.step a x) ht hend
    have hs := safe_step_checked a ⟨x, by omega⟩ hh.1
    refine ⟨hs.1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with he | hm
    · subst y
      exact hs.2
    · exact hh.2 y hm

private theorem cap_state_checked :
    safeObserver.run safeObserver.start
      [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] = (23 : Fin 523) := by
  decide +kernel

private theorem zero_state_checked :
    safeObserver.step (23 : Fin 523) 0 = (23 : Fin 523) := by
  decide +kernel

private theorem region_twenty_three : safeFamilyRegion (23 : Fin 523) := by
  unfold safeFamilyRegion
  decide +kernel

private theorem zeros_state (k : Nat) :
    safeObserver.run (23 : Fin 523) (List.replicate k 0) = (23 : Fin 523) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, DFA.run_cons, zero_state_checked, ih]

private theorem family_safe_state (k : Nat) :
    safeObserver.run safeObserver.start (family k).pairs = (23 : Fin 523) := by
  change safeObserver.run safeObserver.start
    ([8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] ++ List.replicate k 0) = _
  rw [DFA.run_append, cap_state_checked, zeros_state]

private theorem getD_small (xs : List Nat) (i : Nat)
    (h : ∀ a, a ∈ xs → a ≤ 9) : xs.getD i 0 ≤ 9 := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => exact h a List.mem_cons_self
    | succ i =>
      exact ih i (fun b hb => h b (List.mem_cons_of_mem a hb))

/-- The echoed base coordinate alone already forces every Ready member of
this exact family cell to be an original Bad word. -/
theorem base_observation_family_cell_bad (k : Nat) (v : Word)
    (hv : Ready v)
    (hb : observation fullBase v = observation fullBase (family k)) :
    BadWord (width v) (columns v) := by
  have hbase : fullBase.run fullBase.start v.pairs =
      fullBase.run fullBase.start (family k).pairs := congrArg Prod.fst hb
  have hcenter : v.center = some 0 := by
    have hc : v.center = (family k).center := congrArg Prod.snd hb
    exact hc
  have hsafe := full_base_refines_safe v.pairs (family k).pairs hbase
  have hg : safeFamilyRegion (safeObserver.run safeObserver.start v.pairs) := by
    rw [hsafe, family_safe_state]
    exact region_twenty_three
  have hp := (safe_run_small v.pairs safeObserver.start
    (ready_pair_bound v hv) hg).2
  apply finiteBad_sound
  apply Or.inl
  intro i
  apply getD_small
  intro a ha
  simp only [fullCoefficients, List.mem_append, List.mem_reverse] at ha
  rcases ha with (ha | ha) | ha
  · exact hp a ha
  · have he : a = 0 := by
      simpa only [hcenter, Option.toList_some, List.mem_singleton] using ha
    omega
  · exact hp a ha

/-- This retains the original complete decoded-layer signature, exact count,
carry8, true center, Ready domain, and every padding length including zero. -/
theorem full_raw_family_cell_bad (k : Nat) (v : Word)
    (hv : Ready v)
    (he : fullRawSignature v = fullRawSignature (family k)) :
    BadWord (width v) (columns v) := by
  have hb : observation fullBase v = observation fullBase (family k) :=
    observer_preserves_base fullBase imageObserver v (family k)
      (counted_strong_observer_projection v (family k) he)
  exact base_observation_family_cell_bad k v hv hb

/-- The complement of all complete family signature cells. -/
def outsideFamilyCells (v : Word) : Prop :=
  ∀ k : Nat, fullRawSignature v ≠ fullRawSignature (family k)

/-- The SAME accepted safe predecessor lies outside EVERY family cell, while
its genuine original successor enters the chosen cell. -/
theorem family_cell_has_safe_external_predecessor (k : Nat) :
    ∃ p : Word, ModElevenReady p ∧
      ¬ BadWord (width p) (columns p) ∧
      outsideFamilyCells p ∧ stepWord p = family k := by
  obtain ⟨p, hp, hn, he, _⟩ := family_safe_five k
  refine ⟨p, hp, hn, ?_, he⟩
  intro j hj
  exact hn (full_raw_family_cell_bad j p hp.1 hj)

/-- Removing exactly the complete family cells fails the original Ready-word
forward closure condition. This does not assert literal196 reaches a cell. -/
theorem family_cell_complement_not_forward_closed :
    ¬ (∀ v : Word, Ready v → outsideFamilyCells v →
      outsideFamilyCells (stepWord v)) := by
  intro h
  obtain ⟨p, hp, _, hout, he⟩ := family_cell_has_safe_external_predecessor 0
  have hs := h p hp.1 hout
  exact hs 0 (congrArg fullRawSignature he)

#print axioms base_observation_family_cell_bad
#print axioms full_raw_family_cell_bad
#print axioms family_cell_has_safe_external_predecessor
#print axioms family_cell_complement_not_forward_closed

end P196.OriginalCountObserver.QuietGapSignatureBadCell
