import P196.FoldedDFAMonitor.AnchoredReachableOrder.AnchorPrefixBridge

/-! Canonical unused rows for the original folded DFA at the same state count.
Only transitions of inactive states on letters0..18 are reset to state0.
Inactive final flags are false. Valid-letter words, original Admissible
folds and their actual successors are preserved. No equivalence for all
raw Words over the total Nat alphabet is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail
open DecimalDigits FoldedDecimal Agent107.FoldedDFA Agent107.FoldedTransducer
open TwentyOneStateLowerBound AnchoredSuccessorOrder FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def resetTail {N : Nat} (M : DFA N) (K : Nat) : DFA N where
  positive := M.positive
  step := fun q a =>
    if q.val < K then M.step q a
    else if a < 19 then M.start else M.step q a
  final := fun q c => if q.val < K then M.final q c else false

/-- These are only the redundant native transition/final choices. -/
def CanonicalTail {N : Nat} (M : DFA N) (K : Nat) : Prop :=
  (∀ q : Fin N, K ≤ q.val → ∀ a : Nat, a < 19 → M.step q a = M.start) ∧
  (∀ q : Fin N, K ≤ q.val → ∀ c : Option Nat, M.final q c = false)

private theorem step_active {N K : Nat} (M : DFA N)
    (q : Fin N) (hq : q.val < K) (a : Nat) :
    (resetTail M K).step q a = M.step q a := by
  simp only [resetTail, if_pos hq]

private theorem final_active {N K : Nat} (M : DFA N)
    (q : Fin N) (hq : q.val < K) (c : Option Nat) :
    (resetTail M K).final q c = M.final q c := by
  simp only [resetTail, if_pos hq]

private theorem start_lt {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) : M.start.val < K := by
  change 0 < K
  have hl := hn.lower
  omega

theorem reset_tail_canonical {N : Nat} (M : DFA N) (K : Nat) :
    CanonicalTail (resetTail M K) K := by
  constructor
  · intro q hq a ha
    have hnot : ¬ q.val < K := by omega
    change (if q.val < K then M.step q a
      else if a < 19 then M.start else M.step q a) = M.start
    simp only [if_neg hnot, if_pos ha]
  · intro q hq c
    have hnot : ¬ q.val < K := by omega
    simp only [resetTail, if_neg hnot]

/-- The induction is restricted to original valid-letter paths starting
inside the reachable prefix. Invalid Nat symbols are not included. -/
theorem run_reset_tail_valid {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) :
    ∀ xs : List Nat, (∀ a ∈ xs, a < 19) →
      ∀ q : Fin N, q.val < K → (resetTail M K).run q xs = M.run q xs := by
  intro xs
  induction xs with
  | nil => intro _ q _; rfl
  | cons a xs ih =>
      intro hb q hq
      change (resetTail M K).run ((resetTail M K).step q a) xs =
        M.run (M.step q a) xs
      rw [step_active M q hq a]
      exact ih (fun b hh => hb b (List.mem_cons_of_mem a hh))
        (M.step q a) (hn.step_closed q hq a (hb a (List.mem_cons_self)))

theorem accepts_reset_tail_valid {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (w : Word)
    (hw : ∀ a ∈ w.pairs, a < 19) :
    (resetTail M K).accepts w ↔ M.accepts w := by
  have hr := run_reset_tail_valid M hn w.pairs hw M.start (start_lt M hn)
  have hq : (M.run M.start w.pairs).val < K :=
    (hn.reachable_exact _).1 ⟨w.pairs, hw, rfl⟩
  change (resetTail M K).final ((resetTail M K).run M.start w.pairs) w.center = true ↔
    M.final (M.run M.start w.pairs) w.center = true
  rw [hr, final_active M _ hq w.center]

theorem admissible_foldPrefix_letters (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) : ∀ a ∈ (foldPrefix L q).pairs, a < 19 := by
  intro a hm
  change a ∈ List.ofFn (fun i : Fin (L / 2) => q i.val) at hm
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  have hi : i.val < L := by have hb := i.isLt; omega
  have hb := ha.2.2.1 i.val hi
  omega

theorem accepts_reset_tail_foldPrefix {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) :
    (resetTail M K).accepts (foldPrefix L q) ↔ M.accepts (foldPrefix L q) :=
  accepts_reset_tail_valid M hn _ (admissible_foldPrefix_letters L q ha)

theorem closed_reset_tail_iff {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) : Closed (resetTail M K) ↔ Closed M := by
  constructor
  · intro hc L q ha hw
    apply (accepts_reset_tail_foldPrefix M hn _ _ (NormalizationBridge.admissible_next q L ha)).1
    exact hc L q ha ((accepts_reset_tail_foldPrefix M hn L q ha).2 hw)
  · intro hc L q ha hw
    apply (accepts_reset_tail_foldPrefix M hn _ _ (NormalizationBridge.admissible_next q L ha)).2
    exact hc L q ha ((accepts_reset_tail_foldPrefix M hn L q ha).1 hw)

theorem safe_reset_tail_iff {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) : Safe (resetTail M K) ↔ Safe M := by
  constructor
  · intro hs L q ha hw
    exact hs L q ha ((accepts_reset_tail_foldPrefix M hn L q ha).2 hw)
  · intro hs L q ha hw
    exact hs L q ha ((accepts_reset_tail_foldPrefix M hn L q ha).1 hw)

theorem native_labels_reset_tail {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (hl : NativeAnchorLabelsN M) :
    NativeAnchorLabelsN (resetTail M K) := by
  intro i
  have hr := run_reset_tail_valid M hn
    (TwentyStateLowerBound.certificate.«prefix» i) (anchor_prefix_letters i)
    M.start (start_lt M hn)
  change ((resetTail M K).run M.start
    (TwentyStateLowerBound.certificate.«prefix» i)).val = nativeLabelValue i.val
  rw [hr]
  exact hl i

private theorem reachable_iff {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (q : Fin N) :
    ValidReachable (resetTail M K) q ↔ ValidReachable M q := by
  constructor
  · rintro ⟨xs, hx, he⟩
    refine ⟨xs, hx, ?_⟩
    change (resetTail M K).run M.start xs = q at he
    rw [run_reset_tail_valid M hn xs hx M.start (start_lt M hn)] at he
    exact he
  · rintro ⟨xs, hx, he⟩
    refine ⟨xs, hx, ?_⟩
    change (resetTail M K).run M.start xs = q
    rw [run_reset_tail_valid M hn xs hx M.start (start_lt M hn)]
    exact he

private theorem scan_eq {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) :
    scanBelow (resetTail M K) K hn.upper = scanBelow M K hn.upper := by
  funext i
  unfold scanBelow
  apply step_active M
  change i.val / 19 < K
  have hi := i.isLt
  omega

theorem reachable_normal_reset_tail {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) : ReachableNormal (resetTail M K) K := by
  refine ⟨hn.lower, hn.upper, ?_, ?_, ?_, ?_⟩
  · intro q
    exact (reachable_iff M hn q).trans (hn.reachable_exact q)
  · intro q hq a ha
    rw [step_active M q hq a]
    exact hn.step_closed q hq a ha
  · rw [scan_eq M hn]
    exact hn.ordered
  · intro q h20 hq
    obtain ⟨s, hs, a, ha, he⟩ := hn.discovered q h20 hq
    refine ⟨s, hs, a, ha, ?_⟩
    rw [step_active M s (Nat.lt_trans hs hq) a]
    exact he

private theorem anchored_eq {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (hN : 20 ≤ N) :
    anchoredSuccessor (resetTail M K) hN = anchoredSuccessor M hN := by
  funext i
  unfold anchoredSuccessor
  apply step_active M
  change i.val / 19 < K
  have hi := i.isLt
  have hl := hn.lower
  omega

/-- The very same prefix-seen assignment remains valid. -/
theorem prefixSeen_reset_tail {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (hN : 20 ≤ N) (seen : Nat → Fin N → Prop) :
    PrefixSeenConstraints (anchoredSuccessor (resetTail M K) hN) seen ↔
      PrefixSeenConstraints (anchoredSuccessor M hN) seen := by
  rw [anchored_eq M hn hN]

/-- Original existence supplies one same-N representative satisfying all
three normalizations together. The language comparison explicitly keeps
the valid-pair-letter premise; no total-Nat-alphabet equivalence is used. -/
theorem exists_original_inactive_tail_normal_form {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ R : DFA N, ∃ K : Nat, ∃ hN : 20 ≤ N, ∃ seen : Nat → Fin N → Prop,
      Closed R ∧ Safe R ∧ R.accepts ⟨[7], some 18⟩ ∧
      NativeAnchorLabelsN R ∧ ReachableNormal R K ∧
      PrefixSeenConstraints (anchoredSuccessor R hN) seen ∧
      CanonicalTail R K ∧
      (∀ w : Word, (∀ a ∈ w.pairs, a < 19) → (R.accepts w ↔ M.accepts w)) := by
  obtain ⟨S, K, hN, seen, hsc, hss, hseedS, hlS, hnS, hseenS, hlangS⟩ :=
    exists_joint_reachable_prefixSeen_normal_form M hc hs hseed
  have hseedLetters : ∀ a ∈ ([7] : List Nat), a < 19 := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    decide
  refine ⟨resetTail S K, K, hN, seen,
    (closed_reset_tail_iff S hnS).2 hsc,
    (safe_reset_tail_iff S hnS).2 hss,
    (accepts_reset_tail_valid S hnS ⟨[7], some 18⟩ hseedLetters).2 hseedS,
    native_labels_reset_tail S hnS hlS, reachable_normal_reset_tail S hnS,
    (prefixSeen_reset_tail S hnS hN seen).2 hseenS,
    reset_tail_canonical S K, ?_⟩
  intro w hw
  exact (accepts_reset_tail_valid S hnS w hw).trans (hlangS w)

theorem inactive_tail_native_existence_iff {N : Nat} :
    (∃ M : DFA N, Closed M ∧ Safe M ∧ M.accepts ⟨[7], some 18⟩) ↔
    (∃ M : DFA N, ∃ K : Nat, ∃ hN : 20 ≤ N, ∃ seen : Nat → Fin N → Prop,
      Closed M ∧ Safe M ∧ M.accepts ⟨[7], some 18⟩ ∧
      NativeAnchorLabelsN M ∧ ReachableNormal M K ∧
      PrefixSeenConstraints (anchoredSuccessor M hN) seen ∧ CanonicalTail M K) := by
  constructor
  · rintro ⟨M, hc, hs, hseed⟩
    obtain ⟨R, K, hN, seen, hrc, hrs, hseedR, hlR, hnR, hseenR, ht, _⟩ :=
      exists_original_inactive_tail_normal_form M hc hs hseed
    exact ⟨R, K, hN, seen, hrc, hrs, hseedR, hlR, hnR, hseenR, ht⟩
  · rintro ⟨M, _, _, _, hc, hs, hseed, _, _, _, _⟩
    exact ⟨M, hc, hs, hseed⟩

/-- Native row form: active(q) OR transition(q,a,0). -/
theorem inactive_tail_transition_clause {N K : Nat} (M : DFA N)
    (ht : CanonicalTail M K) (q : Fin N) (a : Fin 19) :
    q.val < K ∨ M.step q a.val = M.start := by
  by_cases hq : q.val < K
  · exact Or.inl hq
  · exact Or.inr (ht.1 q (by omega) a.val a.isLt)

/-- Native final form: active(q) OR NOT final(q,c). -/
theorem inactive_tail_final_clause {N K : Nat} (M : DFA N)
    (ht : CanonicalTail M K) (q : Fin N) (c : Option Nat) :
    q.val < K ∨ M.final q c = false := by
  by_cases hq : q.val < K
  · exact Or.inl hq
  · exact Or.inr (ht.2 q (by omega) c)

#print axioms reset_tail_canonical
#print axioms run_reset_tail_valid
#print axioms accepts_reset_tail_valid
#print axioms admissible_foldPrefix_letters
#print axioms accepts_reset_tail_foldPrefix
#print axioms closed_reset_tail_iff
#print axioms safe_reset_tail_iff
#print axioms native_labels_reset_tail
#print axioms reachable_normal_reset_tail
#print axioms prefixSeen_reset_tail
#print axioms exists_original_inactive_tail_normal_form
#print axioms inactive_tail_native_existence_iff
#print axioms inactive_tail_transition_clause
#print axioms inactive_tail_final_clause
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail
