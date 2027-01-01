import P196.OriginalForwardImage.TransducerLists
import P196.Original196ModElevenHistoryDomain

/-!
A causal separation of qqengjchA and kdnerjkhA.
The inverse lists are proved complete for the unchanged original
Admissible/nextWidth/nextColumns semantics, at every input width.
The concrete alias is in the first and second images of a mod11-valid
source, but is not in its third image. No safety claim is made for that
third-image domain.
-/
namespace P196.OriginalCountObserver.ThirdModElevenAliasExclusion

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard
  (V V_foldPrefix ready_foldPrefix stepWord_foldPrefix value_stepWord)
open Agent107.FoldedTransducer.FirstCountFourModEleven
open Agent107.FoldedTransducer.ModElevenHistoryDomain

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def inputCenters : List (Option Nat) :=
  [none, some 0, some 2, some 4, some 6, some 8,
    some 10, some 12, some 14, some 16, some 18]

private theorem terminal_center_mem (s : State) (c : Option Nat)
    (h : Terminal s c) : c ∈ inputCenters := by
  cases c with
  | none => exact List.mem_cons_self
  | some v =>
    have hv : v ≤ 18 ∧ v % 2 = 0 := ⟨h.2.1, h.2.2.1⟩
    have hall : ∀ i : Fin 19, i.val % 2 = 0 →
        some i.val ∈ inputCenters := by decide
    exact hall ⟨v, by omega⟩ hv.2

private def finishedInputs (s : State) (ys : List Nat) (oc : Option Nat) :
    List Word :=
  (inputCenters.filter fun c =>
    decide (Terminal s c ∧ ys = (terminalExtra s c).toList ∧
      oc = terminalCenter s c)).map (fun c => ⟨[], c⟩)

private def prefixInput (q : Nat) (w : Word) : Word :=
  ⟨q :: w.pairs, w.center⟩

/-- Exhaustion follows output length. A terminal may consume its one
extra output cell; both original overflow choices are retained below. -/
def inverseFrom (s : State) : List Nat → Option Nat → List Word
  | [], oc => finishedInputs s [] oc
  | o :: os, oc =>
      finishedInputs s (o :: os) oc ++
      (List.finRange 19).flatMap (fun q =>
        (List.finRange 2).flatMap (fun b =>
          if Transition s q.val (nextState s q.val b.val) ∧
              emit s q.val b.val = o
          then (inverseFrom (nextState s q.val b.val) os oc).map
            (prefixInput q.val)
          else []))

def predecessors (v : Word) : List Word :=
  inverseFrom (initial 0) v.pairs v.center ++
    inverseFrom (initial 1) v.pairs v.center

private theorem finished_mem (s : State) (c : Option Nat)
    (ht : Terminal s c) :
    (⟨[], c⟩ : Word) ∈
      finishedInputs s (terminalExtra s c).toList (terminalCenter s c) := by
  apply List.mem_map.mpr
  refine ⟨c, List.mem_filter.mpr
    ⟨terminal_center_mem s c ht, ?_⟩, rfl⟩
  exact decide_eq_true ⟨ht, rfl, rfl⟩

private theorem finished_subset (s : State) (ys : List Nat)
    (oc : Option Nat) (w : Word)
    (h : w ∈ finishedInputs s ys oc) :
    w ∈ inverseFrom s ys oc := by
  cases ys with
  | nil => exact h
  | cons o os => exact List.mem_append.mpr (Or.inl h)

theorem path_mem_inverse
    {s t : State} {xs ys : List Nat} (hp : PairPath s xs ys t)
    (c : Option Nat) (ht : Terminal t c) :
    (⟨xs, c⟩ : Word) ∈
      inverseFrom s (ys ++ (terminalExtra t c).toList)
        (terminalCenter t c) := by
  induction hp generalizing c with
  | nil s =>
    exact finished_subset s _ _ _ (finished_mem s c ht)
  | @cons s t u q xs ys hedge hpath ih =>
    apply List.mem_append.mpr
    apply Or.inr
    let qf : Fin 19 := ⟨q, by have h := hedge.1; omega⟩
    let bf : Fin 2 := ⟨t.high, by have h := hedge.2.2.1; omega⟩
    have hn : nextState s qf.val bf.val = t := hedge.2.2.2.2.symm
    apply List.mem_flatMap.mpr
    refine ⟨qf, List.mem_ofFn.mpr ⟨qf, rfl⟩, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨bf, List.mem_ofFn.mpr ⟨bf, rfl⟩, ?_⟩
    have hg : Transition s qf.val (nextState s qf.val bf.val) ∧
        emit s qf.val bf.val = emit s q t.high := by
      rw [hn]
      exact ⟨hedge, rfl⟩
    rw [if_pos hg]
    apply List.mem_map.mpr
    refine ⟨⟨xs, c⟩, ?_, rfl⟩
    simpa only [hn] using ih c ht

/-- Every original admissible predecessor is covered. No predecessor
width, parity, overflow bit, or canonical numeral is assumed. -/
theorem original_predecessor_mem
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    foldPrefix L q ∈
      predecessors (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  let p := actualState L q
  have hp : Accepts L q p := actual_accepts L q ha
  obtain ⟨b, hb, h0⟩ := hp.1
  have hpath := PairPath.ofFn (L / 2) q p hp.2.1
  have hm := path_mem_inverse hpath (inputCenter L q) hp.2.2
  have hout : pathOutput L q p =
      foldPrefix (nextWidth q L) (nextColumns q L) :=
    actual_output L q ha
  change foldPrefix L q ∈ inverseFrom (p 0)
    (pathOutput L q p).pairs (pathOutput L q p).center at hm
  rw [h0, hout] at hm
  have hc : b = 0 ∨ b = 1 := by omega
  unfold predecessors
  rcases hc with rfl | rfl
  · exact List.mem_append.mpr (Or.inl hm)
  · exact List.mem_append.mpr (Or.inr hm)

theorem ready_predecessor_mem (w v : Word) (hr : Ready w)
    (he : stepWord w = v) : w ∈ predecessors v := by
  have hm := original_predecessor_mem (width w) (columns w)
    (ready_admissible hr)
  change foldPrefix (width w) (columns w) ∈ predecessors (stepWord w) at hm
  rw [ready_fold hr, he] at hm
  exact hm

def actualTarget : Word := ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩
def aliasTarget : Word := ⟨[10, 3, 13, 4, 17, 9, 10, 7], none⟩
def aliasParent : Word := ⟨[5, 1, 16, 11, 18, 9, 4, 13], none⟩
def aliasGrandparent : Word := ⟨[2, 10, 17, 15, 8, 9, 12, 6], none⟩

theorem alias_predecessor_list :
    predecessors aliasTarget = [aliasParent] := by decide

theorem alias_parent_predecessor_list :
    predecessors aliasParent = [aliasGrandparent] := by decide

theorem alias_original_predecessor
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (he : foldPrefix (nextWidth q L) (nextColumns q L) = aliasTarget) :
    foldPrefix L q = aliasParent := by
  have hm := original_predecessor_mem L q ha
  rw [he, alias_predecessor_list] at hm
  exact List.mem_singleton.mp hm

theorem alias_parent_original_predecessor
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (he : foldPrefix (nextWidth q L) (nextColumns q L) = aliasParent) :
    foldPrefix L q = aliasGrandparent := by
  have hm := original_predecessor_mem L q ha
  rw [he, alias_parent_predecessor_list] at hm
  exact List.mem_singleton.mp hm

private theorem grandparent_inverse_mod11_checked :
    (predecessors aliasGrandparent).all
      (fun w => decide (V w % 11 ≠ 0)) = true := by decide

theorem alias_grandparent_no_valid_parent (w : Word) (hr : Ready w)
    (he : stepWord w = aliasGrandparent) : V w % 11 ≠ 0 := by
  have hm := ready_predecessor_mem w aliasGrandparent hr he
  have hc := List.all_eq_true.mp grandparent_inverse_mod11_checked w hm
  exact of_decide_eq_true hc

/-- The same three actual physical transitions are retained as witnesses. -/
def ThirdModElevenImage (w : Word) : Prop :=
  ∃ w0 w1 w2 : Word,
    Ready w0 ∧ V w0 % 11 = 0 ∧ Ready w1 ∧ Ready w2 ∧
      stepWord w0 = w1 ∧ stepWord w1 = w2 ∧ stepWord w2 = w

theorem alias_not_third_image : ¬ ThirdModElevenImage aliasTarget := by
  rintro ⟨w0, w1, w2, h0, hz, h1, h2, he0, he1, he2⟩
  have hm2 := ready_predecessor_mem w2 aliasTarget h2 he2
  rw [alias_predecessor_list] at hm2
  have hw2 : w2 = aliasParent := List.mem_singleton.mp hm2
  have hm1 := ready_predecessor_mem w1 aliasParent h1 (he1.trans hw2)
  rw [alias_parent_predecessor_list] at hm1
  have hw1 : w1 = aliasGrandparent := List.mem_singleton.mp hm1
  exact alias_grandparent_no_valid_parent w0 h0 (he0.trans hw1) hz

/-- One and two mod11-valid predecessor layers do allow this exact alias.
This records why the third causal layer is needed for this separator. -/
theorem alias_has_valid_two_step_history :
    Ready aliasGrandparent ∧ V aliasGrandparent % 11 = 0 ∧
    Ready aliasParent ∧ V aliasParent % 11 = 0 ∧
    stepWord aliasGrandparent = aliasParent ∧
    stepWord aliasParent = aliasTarget := by decide

theorem alias_in_existing_mod11_image : ModElevenImage aliasTarget := by
  have h := alias_has_valid_two_step_history
  refine ⟨width aliasParent, columns aliasParent,
    ready_admissible h.2.2.1, h.2.2.2.1, ?_⟩
  exact h.2.2.2.2.2

theorem actual_has_valid_third_history :
    ThirdModElevenImage actualTarget := by
  refine ⟨⟨[13, 9, 10, 2, 4, 14, 14], some 10⟩,
    ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩,
    ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩, ?_⟩
  decide

/-- The causal guard alone is not safe: even this literal one-pair
mod11-valid source has a Bad third image. The current repair is a factor
for the full observer, not an original196 safety proof. -/
theorem third_image_has_bad_word :
    ∃ w : Word, ThirdModElevenImage w ∧ Ready w ∧ FiniteBad w := by
  refine ⟨⟨[8], none⟩, ?_, by decide, by decide⟩
  refine ⟨⟨[1], none⟩, ⟨[2], none⟩, ⟨[4], none⟩, ?_⟩
  decide

/-- The new late domain is forward closed under the unchanged physical
step on every Ready word. It is not asserted to avoid BadWord. -/
theorem third_image_closed (w : Word) (hr : Ready w)
    (h : ThirdModElevenImage w) : ThirdModElevenImage (stepWord w) := by
  obtain ⟨w0, w1, w2, h0, hz, h1, h2, he0, he1, he2⟩ := h
  have hz1 : V w1 % 11 = 0 := by
    rw [← he0, value_stepWord w0 h0]
    exact Nat.mod_eq_zero_of_dvd
      (AstraModular.step_preserves_dvd11 _ (Nat.dvd_of_mod_eq_zero hz))
  exact ⟨w1, w2, w, h1, hz1, h2, hr, he1, he2, rfl⟩

theorem third_image_original_closed (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (h : ThirdModElevenImage (foldPrefix L q)) :
    ThirdModElevenImage
      (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  have hs := third_image_closed (foldPrefix L q) (ready_foldPrefix ha) h
  simpa only [stepWord_foldPrefix ha] using hs

/-- The original modular theorem applies at source stage k-3≥5.
All three intermediate words are from the SAME canonical trajectory. -/
theorem canonical_after_eight
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 8 ≤ k) :
    ThirdModElevenImage
      (foldPrefix (iterPairs q L k).1 (iterPairs q L k).2) := by
  have ha : Admissible L q := NormalizationBridge.admissible_congr
    L (columnSum d L) q
    (NormalizationBridge.canonical_admissible 196 d L hCan) hRep
  let w : Nat → Word := fun j =>
    foldPrefix (iterPairs q L j).1 (iterPairs q L j).2
  have hReady : ∀ j, Ready (w j) := fun j =>
    ready_foldPrefix (CarryHistory.iterPairs_admissible q L j ha)
  have hStep : ∀ j, stepWord (w j) = w (j + 1) := fun j =>
    stepWord_foldPrefix (CarryHistory.iterPairs_admissible q L j ha)
  have hz : V (w (k - 3)) % 11 = 0 := by
    change V (foldPrefix (iterPairs q L (k - 3)).1
      (iterPairs q L (k - 3)).2) % 11 = 0
    rw [V_foldPrefix (CarryHistory.iterPairs_admissible q L (k - 3) ha)]
    exact original196_source_mod11_after_five d q L (k - 3)
      hCan hRep (by omega)
  refine ⟨w (k - 3), w ((k - 3) + 1), w ((k - 3) + 2),
    hReady _, hz, hReady _, hReady _, hStep _, ?_, ?_⟩
  · exact hStep _
  · have hIndex : ((k - 3) + 2) + 1 = k := by omega
    simpa only [hIndex] using hStep ((k - 3) + 2)

theorem literal_after_eight (k : Nat) (hk : 8 ≤ k) :
    ThirdModElevenImage
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) :=
  canonical_after_eight DecimalWidthGrowth.digits196 seed196Columns 3 k
    seed196_canonical (fun _ _ => rfl) hk

/-- The eight literal startup states are kept separately from the late
three-step image. This gives a complete original trajectory domain. -/
def startupEight : List Word :=
  [⟨[7], some 18⟩, ⟨[15], some 16⟩,
   ⟨[6, 13], none⟩, ⟨[13, 7], none⟩,
   ⟨[4, 11], some 14⟩, ⟨[9, 3], some 10⟩,
   ⟨[18, 7], some 0⟩, ⟨[9, 16, 7], none⟩]

def ThirdHistoryDomain (w : Word) : Prop :=
  w ∈ startupEight ∨ ThirdModElevenImage w

private theorem startup_eight_checked :
    ∀ i : Fin 8,
      foldPrefix (iterPairs seed196Columns 3 i.val).1
        (iterPairs seed196Columns 3 i.val).2 ∈ startupEight := by decide

private theorem startup_next (w : Word) (hw : w ∈ startupEight) :
    stepWord w ∈ startupEight ∨
      stepWord w =
        foldPrefix (iterPairs seed196Columns 3 8).1
          (iterPairs seed196Columns 3 8).2 := by
  simp only [startupEight, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)

theorem history_domain_closed (w : Word) (hr : Ready w)
    (h : ThirdHistoryDomain w) : ThirdHistoryDomain (stepWord w) := by
  rcases h with hs | hl
  · rcases startup_next w hs with hn | he
    · exact Or.inl hn
    · apply Or.inr
      rw [he]
      exact literal_after_eight 8 (by decide)
  · exact Or.inr (third_image_closed w hr hl)

theorem history_domain_original_closed (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (h : ThirdHistoryDomain (foldPrefix L q)) :
    ThirdHistoryDomain
      (foldPrefix (nextWidth q L) (nextColumns q L)) := by
  have hs := history_domain_closed (foldPrefix L q) (ready_foldPrefix ha) h
  simpa only [stepWord_foldPrefix ha] using hs

theorem history_domain_literal_all_times (k : Nat) :
    ThirdHistoryDomain
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) := by
  by_cases hk : 8 ≤ k
  · exact Or.inr (literal_after_eight k hk)
  · exact Or.inl (startup_eight_checked ⟨k, by omega⟩)

theorem alias_not_history_domain : ¬ ThirdHistoryDomain aliasTarget := by
  rintro (hs | hl)
  · exact (by decide : aliasTarget ∉ startupEight) hs
  · exact alias_not_third_image hl

theorem literal196_alias_ne_all_times (k : Nat) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ≠ aliasTarget := by
  intro he
  have h := history_domain_literal_all_times k
  rw [he] at h
  exact alias_not_history_domain h

#print axioms original_predecessor_mem
#print axioms alias_predecessor_list
#print axioms alias_parent_predecessor_list
#print axioms alias_original_predecessor
#print axioms alias_parent_original_predecessor
#print axioms alias_grandparent_no_valid_parent
#print axioms alias_not_third_image
#print axioms alias_has_valid_two_step_history
#print axioms actual_has_valid_third_history
#print axioms third_image_has_bad_word
#print axioms third_image_closed
#print axioms third_image_original_closed
#print axioms canonical_after_eight
#print axioms history_domain_original_closed
#print axioms history_domain_literal_all_times
#print axioms alias_not_history_domain
#print axioms literal196_alias_ne_all_times

end P196.OriginalCountObserver.ThirdModElevenAliasExclusion
