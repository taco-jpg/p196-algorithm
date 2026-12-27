import P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001

/-! Four additional persistent tags refine the two-label register at exactly
the prefixes [8,12] and [17,4]. All other two-label tags remain unchanged.
The imported width-independent memory theorem is reused. The new finite
projection certificate concerns register transitions only, not reverse-add
transitions. Copied finals preserve the input DFA language; constructing a
new safe closed invariant with newly learned finals remains separate. -/
namespace Agent104.DFASafety.NativeRefinements.AdaptiveThirdPrefixRegister0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.NativeRefinements.PersistentPrefixRegister0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Old tags 184 and 347 represent [8,12] and [17,4]. New tags absorb. -/
def advanceFocusedTag (tag : Fin 385) (a : Fin 19) : Fin 385 :=
  if tag.val = 184 then
    if a.val = 5 ∨ a.val = 8 then ⟨382, by decide⟩ else ⟨381, by decide⟩
  else if tag.val = 347 then
    if a.val = 10 then ⟨384, by decide⟩ else ⟨383, by decide⟩
  else if h : tag.val < 381 then
    let old := advanceTag ⟨tag.val, h⟩ a
    ⟨old.val, by have ho := old.isLt; omega⟩
  else tag

def projectTag (tag : Fin 385) : Fin 381 :=
  if h : tag.val < 381 then ⟨tag.val, h⟩
  else if tag.val < 383 then ⟨184, by decide⟩ else ⟨347, by decide⟩

/-- The focused memory refines every old two-label register transition. -/
theorem next_projection :
    ∀ (tag : Fin 385) (a : Fin 19),
      projectTag (advanceFocusedTag tag a) = advanceTag (projectTag tag) a := by
  intro tag a
  by_cases h184 : tag.val = 184
  · by_cases hc : a.val = 5 ∨ a.val = 8
    · simp [advanceFocusedTag, h184, hc, projectTag, advanceTag] <;> rfl
    · simp [advanceFocusedTag, h184, hc, projectTag, advanceTag] <;> rfl
  · by_cases h347 : tag.val = 347
    · by_cases hc : a.val = 10
      · simp [advanceFocusedTag, h347, hc, projectTag, advanceTag] <;> rfl
      · simp [advanceFocusedTag, h347, hc, projectTag, advanceTag] <;> rfl
    · by_cases hs : tag.val < 381
      · have ht : (advanceTag ⟨tag.val, hs⟩ a).val < 381 :=
          (advanceTag ⟨tag.val, hs⟩ a).isLt
        simp [advanceFocusedTag, h184, h347, hs, projectTag, ht]
      · by_cases h383 : tag.val < 383
        · simp [advanceFocusedTag, h184, h347, hs, projectTag, h383, advanceTag] <;> rfl
        · simp [advanceFocusedTag, h184, h347, hs, projectTag, h383, advanceTag] <;> rfl

def focusedRegister : PrefixRegister 2 385 where
  positive := by decide
  next := advanceFocusedTag
  view := fun tag => tagView (projectTag tag)
  initial_view := rfl
  stable_view := by
    intro tag
    exact twoRegister.stable_view (projectTag tag)
  next_view := by
    intro tag a
    change tagView (projectTag (advanceFocusedTag tag a)) =
      (tagView (projectTag tag) ++ [a.val]).take 2
    rw [next_projection]
    exact twoRegister.next_view (projectTag tag) a

variable {N : Nat}

def embedFocusedState (a : Fin N) (tag : Fin 385) : Fin (N * 385) :=
  ⟨a.val * 385 + tag.val, by have ha := a.isLt; have ht := tag.isLt; omega⟩

def projectFocusedState (s : Fin (N * 385)) : Fin N :=
  ⟨s.val / 385, by have hs := s.isLt; omega⟩

def focusedTagState (s : Fin (N * 385)) : Fin 385 :=
  ⟨s.val % 385, Nat.mod_lt _ (by decide)⟩

def withFocusedThird (M : DFA N) : DFA (N * 385) where
  positive := by have hp := M.positive; omega
  step s q := embedFocusedState (M.step (projectFocusedState s) q)
    (focusedRegister.next (focusedTagState s) (label q))
  final s c := M.final (projectFocusedState s) c

private theorem project_embed (a : Fin N) (tag : Fin 385) :
    projectFocusedState (embedFocusedState a tag) = a := by
  apply Fin.ext
  change (a.val * 385 + tag.val) / 385 = a.val
  have ht := tag.isLt
  omega

private theorem tag_embed (a : Fin N) (tag : Fin 385) :
    focusedTagState (embedFocusedState a tag) = tag := by
  apply Fin.ext
  change (a.val * 385 + tag.val) % 385 = tag.val
  have ht := tag.isLt
  omega

private theorem step_projection (M : DFA N) (s : Fin (N * 385)) (q : Nat) :
    projectFocusedState ((withFocusedThird M).step s q) = M.step (projectFocusedState s) q := by
  exact project_embed _ _

private theorem run_projection (M : DFA N) (s : Fin (N * 385))
    (xs : List Nat) :
    projectFocusedState ((withFocusedThird M).run s xs) = M.run (projectFocusedState s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_projection] using
        ih ((withFocusedThird M).step s q)

theorem acceptance_iff (M : DFA N) (w : Word) :
    (withFocusedThird M).accepts w ↔ M.accepts w := by
  change M.final
    (projectFocusedState ((withFocusedThird M).run (withFocusedThird M).start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [run_projection]
  have hstart : projectFocusedState (withFocusedThird M).start = M.start := by
    apply Fin.ext
    change 0 / 385 = 0
    exact Nat.zero_div 385
  rw [hstart]

private theorem tag_step_formula (M : DFA N) (s : Fin (N * 385)) (q : Nat) :
    focusedTagState ((withFocusedThird M).step s q) =
      focusedRegister.next (focusedTagState s) (label q) := by
  exact tag_embed _ _

private theorem tag_run_projection (M : DFA N) (s : Fin (N * 385))
    (xs : List Nat) :
    focusedTagState ((withFocusedThird M).run s xs) = memoryRun focusedRegister (focusedTagState s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, memoryRun, tag_step_formula] using
        ih ((withFocusedThird M).step s q)

theorem run_prefix_view (M : DFA N) (xs : List Nat) :
    focusedRegister.view (focusedTagState ((withFocusedThird M).run (withFocusedThird M).start xs)) =
      (xs.map (fun q => q % 19)).take 2 := by
  rw [tag_run_projection, memory_run_view]
  rfl

theorem equal_runs_have_equal_prefixes (M : DFA N) (xs ys : List Nat)
    (h : (withFocusedThird M).run (withFocusedThird M).start xs =
      (withFocusedThird M).run (withFocusedThird M).start ys) :
    (xs.map (fun q => q % 19)).take 2 =
      (ys.map (fun q => q % 19)).take 2 := by
  have hp := congrArg (fun s => focusedRegister.view (focusedTagState s)) h
  exact (run_prefix_view M xs).symm.trans (hp.trans (run_prefix_view M ys))

private theorem absorbing_next (tag : Fin 385) (h : 381 ≤ tag.val)
    (a : Fin 19) : advanceFocusedTag tag a = tag := by
  have h184 : tag.val ≠ 184 := by omega
  have h347 : tag.val ≠ 347 := by omega
  have h381 : ¬ tag.val < 381 := by omega
  simp [advanceFocusedTag, h184, h347, h381]

private theorem absorbing_run (tag : Fin 385) (h : 381 ≤ tag.val)
    (xs : List Nat) : memoryRun focusedRegister tag xs = tag := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
      change memoryRun focusedRegister (advanceFocusedTag tag (label q)) xs = tag
      rw [absorbing_next tag h]
      exact ih

private theorem memory_append (tag : Fin 385) (xs ys : List Nat) :
    memoryRun focusedRegister tag (xs ++ ys) =
      memoryRun focusedRegister (memoryRun focusedRegister tag xs) ys := by
  induction xs generalizing tag with
  | nil => rfl
  | cons q xs ih =>
      exact ih (focusedRegister.next tag (label q))

private theorem tag_after_prefix (M : DFA N) (xs ys : List Nat)
    (tag : Fin 385)
    (hp : memoryRun focusedRegister ⟨0, by decide⟩ xs = tag)
    (h : 381 ≤ tag.val) :
    focusedTagState ((withFocusedThird M).run (withFocusedThird M).start
      (xs ++ ys)) = tag := by
  rw [tag_run_projection]
  change memoryRun focusedRegister ⟨0, by decide⟩ (xs ++ ys) = tag
  rw [memory_append, hp]
  exact absorbing_run tag h ys

private theorem tag_distinguishes (M : DFA N) {xs ys : List Nat}
    {a b : Fin 385}
    (hx : focusedTagState ((withFocusedThird M).run
      (withFocusedThird M).start xs) = a)
    (hy : focusedTagState ((withFocusedThird M).run
      (withFocusedThird M).start ys) = b)
    (hab : a ≠ b) :
    (withFocusedThird M).run (withFocusedThird M).start xs ≠
      (withFocusedThird M).run (withFocusedThird M).start ys := by
  intro h
  apply hab
  exact hx.symm.trans ((congrArg focusedTagState h).trans hy)

/-- All five observed alias families are separated for arbitrary later suffixes.
The final short word is exactly [8,12], with no unmentioned suffix. -/
theorem current_aliases_separated (M : DFA N) (xs ys : List Nat) :
    ((withFocusedThird M).run (withFocusedThird M).start ([8,12,4] ++ xs) ≠
      (withFocusedThird M).run (withFocusedThird M).start ([8,12,5] ++ ys)) ∧
    ((withFocusedThird M).run (withFocusedThird M).start ([8,12,13] ++ xs) ≠
      (withFocusedThird M).run (withFocusedThird M).start ([8,12,8] ++ ys)) ∧
    ((withFocusedThird M).run (withFocusedThird M).start ([17,4,17] ++ xs) ≠
      (withFocusedThird M).run (withFocusedThird M).start ([17,4,10] ++ ys)) ∧
    ((withFocusedThird M).run (withFocusedThird M).start ([8,12,5] ++ xs) ≠
      (withFocusedThird M).run (withFocusedThird M).start ([8,12,4] ++ ys)) ∧
    ((withFocusedThird M).run (withFocusedThird M).start ([8,12,5] ++ xs) ≠
      (withFocusedThird M).run (withFocusedThird M).start [8,12]) := by
  have h4 (zs : List Nat) :
      focusedTagState ((withFocusedThird M).run (withFocusedThird M).start
        ([8,12,4] ++ zs)) = ⟨381, by decide⟩ :=
    tag_after_prefix M [8,12,4] zs ⟨381, by decide⟩ rfl (by decide)
  have h5 (zs : List Nat) :
      focusedTagState ((withFocusedThird M).run (withFocusedThird M).start
        ([8,12,5] ++ zs)) = ⟨382, by decide⟩ :=
    tag_after_prefix M [8,12,5] zs ⟨382, by decide⟩ rfl (by decide)
  have h13 (zs : List Nat) :
      focusedTagState ((withFocusedThird M).run (withFocusedThird M).start
        ([8,12,13] ++ zs)) = ⟨381, by decide⟩ :=
    tag_after_prefix M [8,12,13] zs ⟨381, by decide⟩ rfl (by decide)
  have h8 (zs : List Nat) :
      focusedTagState ((withFocusedThird M).run (withFocusedThird M).start
        ([8,12,8] ++ zs)) = ⟨382, by decide⟩ :=
    tag_after_prefix M [8,12,8] zs ⟨382, by decide⟩ rfl (by decide)
  have h17 (zs : List Nat) :
      focusedTagState ((withFocusedThird M).run (withFocusedThird M).start
        ([17,4,17] ++ zs)) = ⟨383, by decide⟩ :=
    tag_after_prefix M [17,4,17] zs ⟨383, by decide⟩ rfl (by decide)
  have h10 (zs : List Nat) :
      focusedTagState ((withFocusedThird M).run (withFocusedThird M).start
        ([17,4,10] ++ zs)) = ⟨384, by decide⟩ :=
    tag_after_prefix M [17,4,10] zs ⟨384, by decide⟩ rfl (by decide)
  have hshort :
      focusedTagState ((withFocusedThird M).run (withFocusedThird M).start
        [8,12]) = ⟨184, by decide⟩ := by
    rw [tag_run_projection]
    rfl
  exact ⟨tag_distinguishes M (h4 xs) (h5 ys) (by decide),
    tag_distinguishes M (h13 xs) (h8 ys) (by decide),
    tag_distinguishes M (h17 xs) (h10 ys) (by decide),
    tag_distinguishes M (h5 xs) (h4 ys) (by decide),
    tag_distinguishes M (h5 xs) hshort (by decide)⟩

theorem original196_invariant_lifts (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    Agent104.DFASafety.FinitePrefixCertificate.Closed (withFocusedThird M) ∧
    Agent104.DFASafety.FinitePrefixCertificate.Safe (withFocusedThird M) ∧
    (withFocusedThird M).accepts ⟨[7], some 18⟩ := by
  refine ⟨?_, ?_, (acceptance_iff M _).mpr hseed⟩
  · intro L q hAd ha
    apply (acceptance_iff M _).mpr
    exact hc L q hAd ((acceptance_iff M _).mp ha)
  · intro L q hAd ha
    exact hs L q hAd ((acceptance_iff M _).mp ha)

#print axioms next_projection
#print axioms acceptance_iff
#print axioms run_prefix_view
#print axioms current_aliases_separated
#print axioms original196_invariant_lifts
end Agent104.DFASafety.NativeRefinements.AdaptiveThirdPrefixRegister0001
