import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! A reusable finite prefix-register certificate, parameterized by width and
register size, with the concrete width-two register used by the current
candidate. The generic induction does not depend on width two. The original
DFA run and optional center are preserved by projection. No invalid language
is repaired by merely copying its finals. -/
namespace Agent104.DFASafety.NativeRefinements.PersistentPrefixRegister0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def label (q : Nat) : Fin 19 := ⟨q % 19, Nat.mod_lt _ (by decide)⟩

structure PrefixRegister (width R : Nat) where
  positive : 0 < R
  next : Fin R → Fin 19 → Fin R
  view : Fin R → List Nat
  initial_view : view ⟨0, positive⟩ = []
  stable_view : ∀ r, (view r).take width = view r
  next_view : ∀ r a, view (next r a) = (view r ++ [a.val]).take width

def memoryRun {width R : Nat} (reg : PrefixRegister width R) :
    Fin R → List Nat → Fin R
  | r, [] => r
  | r, q :: xs => memoryRun reg (reg.next r (label q)) xs

private theorem take_append_prefix (xs ys : List Nat) (k : Nat) :
    (xs.take k ++ ys).take k = (xs ++ ys).take k := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
      cases xs with
      | nil => rfl
      | cons a xs =>
          simpa only [List.take_succ_cons, List.cons_append] using
            congrArg (List.cons a) (ih xs)

/-- Width-independent correspondence for every later register instance. -/
theorem memory_run_view {width R : Nat} (reg : PrefixRegister width R)
    (r : Fin R) (xs : List Nat) :
    reg.view (memoryRun reg r xs) =
      (reg.view r ++ xs.map (fun q => q % 19)).take width := by
  induction xs generalizing r with
  | nil =>
      simpa only [memoryRun, List.map_nil, List.append_nil] using
        (reg.stable_view r).symm
  | cons q xs ih =>
      change reg.view (memoryRun reg (reg.next r (label q)) xs) = _
      rw [ih, reg.next_view, take_append_prefix]
      simp only [label, List.map_cons, List.append_assoc, List.singleton_append]

def advanceTag (tag : Fin 381) (a : Fin 19) : Fin 381 :=
  if h0 : tag.val = 0 then
    ⟨1 + a.val, by have ha := a.isLt; omega⟩
  else if h1 : tag.val < 20 then
    ⟨20 + (tag.val - 1) * 19 + a.val, by have ha := a.isLt; omega⟩
  else tag

def tagView (tag : Fin 381) : List Nat :=
  if tag.val = 0 then []
  else if tag.val < 20 then [tag.val - 1]
  else [(tag.val - 20) / 19, (tag.val - 20) % 19]

def twoRegister : PrefixRegister 2 381 where
  positive := by decide
  next := advanceTag
  view := tagView
  initial_view := rfl
  stable_view := by decide +kernel
  next_view := by decide +kernel

variable {N : Nat}

def embedState (a : Fin N) (tag : Fin 381) : Fin (N * 381) :=
  ⟨a.val * 381 + tag.val, by have ha := a.isLt; have ht := tag.isLt; omega⟩

def projectState (s : Fin (N * 381)) : Fin N :=
  ⟨s.val / 381, by have hs := s.isLt; omega⟩

def tagState (s : Fin (N * 381)) : Fin 381 :=
  ⟨s.val % 381, Nat.mod_lt _ (by decide)⟩

def withTwoPairs (M : DFA N) : DFA (N * 381) where
  positive := by have hp := M.positive; omega
  step s q := embedState (M.step (projectState s) q)
    (twoRegister.next (tagState s) (label q))
  final s c := M.final (projectState s) c

private theorem project_embed (a : Fin N) (tag : Fin 381) :
    projectState (embedState a tag) = a := by
  apply Fin.ext
  change (a.val * 381 + tag.val) / 381 = a.val
  have ht := tag.isLt
  omega

private theorem tag_embed (a : Fin N) (tag : Fin 381) :
    tagState (embedState a tag) = tag := by
  apply Fin.ext
  change (a.val * 381 + tag.val) % 381 = tag.val
  have ht := tag.isLt
  omega

private theorem step_projection (M : DFA N) (s : Fin (N * 381)) (q : Nat) :
    projectState ((withTwoPairs M).step s q) = M.step (projectState s) q := by
  exact project_embed _ _

private theorem run_projection (M : DFA N) (s : Fin (N * 381))
    (xs : List Nat) :
    projectState ((withTwoPairs M).run s xs) = M.run (projectState s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_projection] using
        ih ((withTwoPairs M).step s q)

theorem acceptance_iff (M : DFA N) (w : Word) :
    (withTwoPairs M).accepts w ↔ M.accepts w := by
  change M.final
    (projectState ((withTwoPairs M).run (withTwoPairs M).start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [run_projection]
  have hstart : projectState (withTwoPairs M).start = M.start := by
    apply Fin.ext
    change 0 / 381 = 0
    exact Nat.zero_div 381
  rw [hstart]

private theorem tag_step_formula (M : DFA N) (s : Fin (N * 381)) (q : Nat) :
    tagState ((withTwoPairs M).step s q) =
      twoRegister.next (tagState s) (label q) := by
  exact tag_embed _ _

private theorem tag_run_projection (M : DFA N) (s : Fin (N * 381))
    (xs : List Nat) :
    tagState ((withTwoPairs M).run s xs) = memoryRun twoRegister (tagState s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, memoryRun, tag_step_formula] using
        ih ((withTwoPairs M).step s q)

theorem run_prefix_view (M : DFA N) (xs : List Nat) :
    twoRegister.view (tagState ((withTwoPairs M).run (withTwoPairs M).start xs)) =
      (xs.map (fun q => q % 19)).take 2 := by
  rw [tag_run_projection, memory_run_view]
  rfl

theorem equal_runs_have_equal_prefixes (M : DFA N) (xs ys : List Nat)
    (h : (withTwoPairs M).run (withTwoPairs M).start xs =
      (withTwoPairs M).run (withTwoPairs M).start ys) :
    (xs.map (fun q => q % 19)).take 2 =
      (ys.map (fun q => q % 19)).take 2 := by
  have hp := congrArg (fun s => twoRegister.view (tagState s)) h
  exact (run_prefix_view M xs).symm.trans (hp.trans (run_prefix_view M ys))

/-- Both surviving aliases in the exact first-label trial are removed. -/
theorem current_aliases_separated (M : DFA N) :
    ((withTwoPairs M).run (withTwoPairs M).start [8, 8, 0, 1, 0, 18] ≠
      (withTwoPairs M).run (withTwoPairs M).start [8, 9, 0, 18]) ∧
    ((withTwoPairs M).run (withTwoPairs M).start [13, 0, 13, 4, 17] ≠
      (withTwoPairs M).run (withTwoPairs M).start [13, 7, 0]) := by
  constructor
  · intro h
    have hp := equal_runs_have_equal_prefixes M _ _ h
    have hv := congrArg (fun xs : List Nat => xs.getD 1 0) hp
    change 8 = 9 at hv
    omega
  · intro h
    have hp := equal_runs_have_equal_prefixes M _ _ h
    have hv := congrArg (fun xs : List Nat => xs.getD 1 0) hp
    change 0 = 7 at hv
    omega

theorem original196_invariant_lifts (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    Agent104.DFASafety.FinitePrefixCertificate.Closed (withTwoPairs M) ∧
    Agent104.DFASafety.FinitePrefixCertificate.Safe (withTwoPairs M) ∧
    (withTwoPairs M).accepts ⟨[7], some 18⟩ := by
  refine ⟨?_, ?_, (acceptance_iff M _).mpr hseed⟩
  · intro L q hAd ha
    apply (acceptance_iff M _).mpr
    exact hc L q hAd ((acceptance_iff M _).mp ha)
  · intro L q hAd ha
    exact hs L q hAd ((acceptance_iff M _).mp ha)

#print axioms memory_run_view
#print axioms acceptance_iff
#print axioms run_prefix_view
#print axioms current_aliases_separated
#print axioms original196_invariant_lifts
end Agent104.DFASafety.NativeRefinements.PersistentPrefixRegister0001
