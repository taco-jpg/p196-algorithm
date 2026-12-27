import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! A run-preserving repair rule for repeated one-symbol prefix collisions.
Two fresh states isolate the empty prefix and an arbitrary exact one-symbol
prefix; all later runs project to the old DFA. Prior state separations survive
the projection. The final theorem applies this construction to the original
seed prefix and its genuine first-successor prefix simultaneously. No invalid
monitor is made Closed or Safe, and no candidate-only reachability is asserted. -/
namespace Agent104.DFASafety.NativeRefinements.FreshSymbolPrefixIsolation0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

variable (symbol : Nat)
variable {N : Nat}

def embedState (a : Fin N) : Fin (N + 2) :=
  ⟨a.val + 2, by have ha := a.isLt; omega⟩

def freshState (N : Nat) : Fin (N + 2) := ⟨1, by omega⟩

def projectState (M : DFA N) (s : Fin (N + 2)) : Fin N :=
  if h0 : s.val = 0 then M.start
  else if h1 : s.val = 1 then M.step M.start symbol
  else ⟨s.val - 2, by have hs := s.isLt; omega⟩

def withFreshSymbol (M : DFA N) : DFA (N + 2) where
  positive := by omega
  step s q :=
    if s.val = 0 then
      if q = symbol then freshState N else embedState (M.step M.start q)
    else embedState (M.step (projectState symbol M s) q)
  final s c := M.final (projectState symbol M s) c

private theorem project_embed (M : DFA N) (a : Fin N) :
    projectState symbol M (embedState a) = a := by
  have h0 : (embedState a).val ≠ 0 := by
    change a.val + 2 ≠ 0
    omega
  have h1 : (embedState a).val ≠ 1 := by
    change a.val + 2 ≠ 1
    omega
  apply Fin.ext
  simp [projectState, h0, h1, embedState]

private theorem project_fresh (M : DFA N) :
    projectState symbol M (freshState N) = M.step M.start symbol := by
  rfl

private theorem step_projection (M : DFA N) (s : Fin (N + 2)) (q : Nat) :
    projectState symbol M ((withFreshSymbol symbol M).step s q) =
      M.step (projectState symbol M s) q := by
  change projectState symbol M
    (if s.val = 0 then
      (if q = symbol then freshState N else embedState (M.step M.start q))
     else embedState (M.step (projectState symbol M s) q)) = _
  by_cases h0 : s.val = 0
  · rw [if_pos h0]
    have hp : projectState symbol M s = M.start := by
      simp [projectState, h0]
    rw [hp]
    by_cases hq : q = symbol
    · rw [if_pos hq]
      subst q
      exact project_fresh symbol M
    · rw [if_neg hq, project_embed]
  · rw [if_neg h0, project_embed]

private theorem run_projection (M : DFA N) (s : Fin (N + 2))
    (xs : List Nat) :
    projectState symbol M ((withFreshSymbol symbol M).run s xs) =
      M.run (projectState symbol M s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_projection] using
        ih ((withFreshSymbol symbol M).step s q)

theorem acceptance_iff (M : DFA N) (w : Word) :
    (withFreshSymbol symbol M).accepts w ↔ M.accepts w := by
  change M.final
    (projectState symbol M ((withFreshSymbol symbol M).run (withFreshSymbol symbol M).start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [run_projection]
  rfl

private theorem step_embedded (M : DFA N) (a : Fin N) (q : Nat) :
    (withFreshSymbol symbol M).step (embedState a) q = embedState (M.step a q) := by
  have h0 : (embedState a).val ≠ 0 := by
    change a.val + 2 ≠ 0
    omega
  change
    (if (embedState a).val = 0 then
      (if q = symbol then freshState N else embedState (M.step M.start q))
     else embedState (M.step (projectState symbol M (embedState a)) q)) =
      embedState (M.step a q)
  rw [if_neg h0, project_embed]

private theorem run_embedded (M : DFA N) (a : Fin N) (xs : List Nat) :
    (withFreshSymbol symbol M).run (embedState a) xs = embedState (M.run a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_embedded] using ih (M.step a q)

private theorem step_start_other (M : DFA N) (q : Nat) (hq : q ≠ symbol) :
    (withFreshSymbol symbol M).step (withFreshSymbol symbol M).start q =
      embedState (M.step M.start q) := by
  change (if q = symbol then freshState N else embedState (M.step M.start q)) = _
  rw [if_neg hq]

theorem symbol_prefix_unique (M : DFA N) (xs : List Nat)
    (h : (withFreshSymbol symbol M).run (withFreshSymbol symbol M).start xs = freshState N) :
    xs = [symbol] := by
  cases xs with
  | nil =>
      have hv := congrArg Fin.val h
      change 0 = 1 at hv
      omega
  | cons q ys =>
      by_cases hq : q = symbol
      · subst q
        cases ys with
        | nil => rfl
        | cons r zs =>
            have hrun :
                (withFreshSymbol symbol M).run (withFreshSymbol symbol M).start (symbol :: r :: zs) =
                  embedState (M.run (M.step (M.step M.start symbol) r) zs) := by
              calc
                (withFreshSymbol symbol M).run (withFreshSymbol symbol M).start (symbol :: r :: zs) =
                    (withFreshSymbol symbol M).run (freshState N) (r :: zs) := by
                      rw [DFA.run_cons]
                      change (withFreshSymbol symbol M).run
                        (if symbol = symbol then freshState N
                         else embedState (M.step M.start symbol)) (r :: zs) = _
                      rw [if_pos rfl]
                _ = (withFreshSymbol symbol M).run
                    (embedState (M.step (M.step M.start symbol) r)) zs := rfl
                _ = embedState (M.run (M.step (M.step M.start symbol) r) zs) :=
                  run_embedded symbol M _ _
            rw [hrun] at h
            have hv := congrArg Fin.val h
            change (M.run (M.step (M.step M.start symbol) r) zs).val + 2 = 1 at hv
            omega
      · have hrun :
            (withFreshSymbol symbol M).run (withFreshSymbol symbol M).start (q :: ys) =
              embedState (M.run (M.step M.start q) ys) := by
          rw [DFA.run_cons, step_start_other symbol M q hq, run_embedded]
        rw [hrun] at h
        have hv := congrArg Fin.val h
        change (M.run (M.step M.start q) ys).val + 2 = 1 at hv
        omega

theorem original196_invariant_lifts (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    Agent104.DFASafety.FinitePrefixCertificate.Closed (withFreshSymbol symbol M) ∧
    Agent104.DFASafety.FinitePrefixCertificate.Safe (withFreshSymbol symbol M) ∧
    (withFreshSymbol symbol M).accepts ⟨[7], some 18⟩ := by
  refine ⟨?_, ?_, (acceptance_iff symbol M _).mpr hseed⟩
  · intro L q hAd ha
    apply (acceptance_iff symbol M _).mpr
    exact hc L q hAd ((acceptance_iff symbol M _).mp ha)
  · intro L q hAd ha
    exact hs L q hAd ((acceptance_iff symbol M _).mp ha)


private theorem run_equality_projects (M : DFA N) (xs ys : List Nat)
    (h : (withFreshSymbol symbol M).run (withFreshSymbol symbol M).start xs =
      (withFreshSymbol symbol M).run (withFreshSymbol symbol M).start ys) :
    M.run M.start xs = M.run M.start ys := by
  have hp := congrArg (projectState symbol M) h
  rw [run_projection, run_projection] at hp
  exact hp

/-- The two concrete positive prefixes can both remain singleton run classes. -/
theorem seed_and_first_successor_unique (M : DFA N) (xs : List Nat) :
    let A := withFreshSymbol 7 M
    let B := withFreshSymbol 15 A
    (B.run B.start xs = B.run B.start [7] → xs = [7]) ∧
    (B.run B.start xs = B.run B.start [15] → xs = [15]) := by
  dsimp only
  constructor
  · intro h
    have hp := run_equality_projects 15 (withFreshSymbol 7 M) xs [7] h
    change (withFreshSymbol 7 M).run (withFreshSymbol 7 M).start xs =
      freshState N at hp
    exact symbol_prefix_unique 7 M xs hp
  · intro h
    change (withFreshSymbol 15 (withFreshSymbol 7 M)).run
      (withFreshSymbol 15 (withFreshSymbol 7 M)).start xs =
        freshState (N + 2) at h
    exact symbol_prefix_unique 15 (withFreshSymbol 7 M) xs h

#print axioms acceptance_iff
#print axioms symbol_prefix_unique
#print axioms original196_invariant_lifts
#print axioms seed_and_first_successor_unique
end Agent104.DFASafety.NativeRefinements.FreshSymbolPrefixIsolation0001
