import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! A concrete language-preserving repair rule for the repeated seed-prefix
quotient collisions. Two fresh states isolate the empty prefix and exactly
[7]; all later runs project to the old DFA. This does not construct a Closed
and Safe monitor from an invalid one and does not assert reachability of any
candidate-only accepted input. It justifies the corresponding search restriction
without an upper bound on the number of states. -/
namespace Agent104.DFASafety.NativeRefinements.FreshSeedPrefixIsolation0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

variable {N : Nat}

def embedState (a : Fin N) : Fin (N + 2) :=
  ⟨a.val + 2, by have ha := a.isLt; omega⟩

def seedState (N : Nat) : Fin (N + 2) := ⟨1, by omega⟩

def projectState (M : DFA N) (s : Fin (N + 2)) : Fin N :=
  if h0 : s.val = 0 then M.start
  else if h1 : s.val = 1 then M.step M.start 7
  else ⟨s.val - 2, by have hs := s.isLt; omega⟩

def withFreshSeed (M : DFA N) : DFA (N + 2) where
  positive := by omega
  step s q :=
    if s.val = 0 then
      if q = 7 then seedState N else embedState (M.step M.start q)
    else embedState (M.step (projectState M s) q)
  final s c := M.final (projectState M s) c

private theorem project_embed (M : DFA N) (a : Fin N) :
    projectState M (embedState a) = a := by
  have h0 : (embedState a).val ≠ 0 := by
    change a.val + 2 ≠ 0
    omega
  have h1 : (embedState a).val ≠ 1 := by
    change a.val + 2 ≠ 1
    omega
  apply Fin.ext
  simp [projectState, h0, h1, embedState]

private theorem project_seed (M : DFA N) :
    projectState M (seedState N) = M.step M.start 7 := by
  rfl

private theorem step_projection (M : DFA N) (s : Fin (N + 2)) (q : Nat) :
    projectState M ((withFreshSeed M).step s q) =
      M.step (projectState M s) q := by
  change projectState M
    (if s.val = 0 then
      (if q = 7 then seedState N else embedState (M.step M.start q))
     else embedState (M.step (projectState M s) q)) = _
  by_cases h0 : s.val = 0
  · rw [if_pos h0]
    have hp : projectState M s = M.start := by
      simp [projectState, h0]
    rw [hp]
    by_cases hq : q = 7
    · rw [if_pos hq]
      subst q
      exact project_seed M
    · rw [if_neg hq, project_embed]
  · rw [if_neg h0, project_embed]

private theorem run_projection (M : DFA N) (s : Fin (N + 2))
    (xs : List Nat) :
    projectState M ((withFreshSeed M).run s xs) =
      M.run (projectState M s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_projection] using
        ih ((withFreshSeed M).step s q)

theorem acceptance_iff (M : DFA N) (w : Word) :
    (withFreshSeed M).accepts w ↔ M.accepts w := by
  change M.final
    (projectState M ((withFreshSeed M).run (withFreshSeed M).start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [run_projection]
  rfl

private theorem step_embedded (M : DFA N) (a : Fin N) (q : Nat) :
    (withFreshSeed M).step (embedState a) q = embedState (M.step a q) := by
  have h0 : (embedState a).val ≠ 0 := by
    change a.val + 2 ≠ 0
    omega
  change
    (if (embedState a).val = 0 then
      (if q = 7 then seedState N else embedState (M.step M.start q))
     else embedState (M.step (projectState M (embedState a)) q)) =
      embedState (M.step a q)
  rw [if_neg h0, project_embed]

private theorem run_embedded (M : DFA N) (a : Fin N) (xs : List Nat) :
    (withFreshSeed M).run (embedState a) xs = embedState (M.run a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_embedded] using ih (M.step a q)

private theorem step_start_other (M : DFA N) (q : Nat) (hq : q ≠ 7) :
    (withFreshSeed M).step (withFreshSeed M).start q =
      embedState (M.step M.start q) := by
  change (if q = 7 then seedState N else embedState (M.step M.start q)) = _
  rw [if_neg hq]

theorem seed_prefix_unique (M : DFA N) (xs : List Nat)
    (h : (withFreshSeed M).run (withFreshSeed M).start xs = seedState N) :
    xs = [7] := by
  cases xs with
  | nil =>
      have hv := congrArg Fin.val h
      change 0 = 1 at hv
      omega
  | cons q ys =>
      by_cases hq : q = 7
      · subst q
        cases ys with
        | nil => rfl
        | cons r zs =>
            have hrun :
                (withFreshSeed M).run (withFreshSeed M).start (7 :: r :: zs) =
                  embedState (M.run (M.step (M.step M.start 7) r) zs) := by
              calc
                (withFreshSeed M).run (withFreshSeed M).start (7 :: r :: zs) =
                    (withFreshSeed M).run (seedState N) (r :: zs) := rfl
                _ = (withFreshSeed M).run
                    (embedState (M.step (M.step M.start 7) r)) zs := rfl
                _ = embedState (M.run (M.step (M.step M.start 7) r) zs) :=
                  run_embedded M _ _
            rw [hrun] at h
            have hv := congrArg Fin.val h
            change (M.run (M.step (M.step M.start 7) r) zs).val + 2 = 1 at hv
            omega
      · have hrun :
            (withFreshSeed M).run (withFreshSeed M).start (q :: ys) =
              embedState (M.run (M.step M.start q) ys) := by
          rw [DFA.run_cons, step_start_other M q hq, run_embedded]
        rw [hrun] at h
        have hv := congrArg Fin.val h
        change (M.run (M.step M.start q) ys).val + 2 = 1 at hv
        omega

theorem original196_invariant_lifts (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    Agent104.DFASafety.FinitePrefixCertificate.Closed (withFreshSeed M) ∧
    Agent104.DFASafety.FinitePrefixCertificate.Safe (withFreshSeed M) ∧
    (withFreshSeed M).accepts ⟨[7], some 18⟩ := by
  refine ⟨?_, ?_, (acceptance_iff M _).mpr hseed⟩
  · intro L q hAd ha
    apply (acceptance_iff M _).mpr
    exact hc L q hAd ((acceptance_iff M _).mp ha)
  · intro L q hAd ha
    exact hs L q hAd ((acceptance_iff M _).mp ha)

#print axioms acceptance_iff
#print axioms seed_prefix_unique
#print axioms original196_invariant_lifts
end Agent104.DFASafety.NativeRefinements.FreshSeedPrefixIsolation0001
