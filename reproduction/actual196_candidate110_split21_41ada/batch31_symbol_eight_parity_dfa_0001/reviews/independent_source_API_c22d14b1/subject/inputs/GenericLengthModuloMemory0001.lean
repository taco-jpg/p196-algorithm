import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! A generic positive-modulus length register. Both run erasure and the
length correspondence are proved once for arbitrary modulus m. The current
candidate specializes m=3 to separate all three saved aliases, including
the repeated two-9 block. This is not an original-196 trajectory claim. -/
namespace Agent104.DFASafety.NativeRefinements.GenericLengthModuloMemory0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
variable {N m : Nat}

def embedState (a : Fin N) (r : Fin m) : Fin (N * m) :=
  ⟨a.val * m + r.val, by
    calc
      a.val * m + r.val < a.val * m + m := Nat.add_lt_add_left r.isLt _
      _ = (a.val + 1) * m := (Nat.succ_mul a.val m).symm
      _ ≤ N * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt a.isLt)⟩

def projectState (hm : 0 < m) (s : Fin (N * m)) : Fin N :=
  ⟨s.val / m, (Nat.div_lt_iff_lt_mul hm).mpr s.isLt⟩

def clockState (hm : 0 < m) (s : Fin (N * m)) : Fin m :=
  ⟨s.val % m, Nat.mod_lt _ hm⟩

def withLengthMod (m : Nat) (hm : 0 < m) (M : DFA N) : DFA (N * m) where
  positive := Nat.mul_pos M.positive hm
  step s q := embedState (M.step (projectState hm s) q)
    ⟨((clockState hm s).val + 1) % m, Nat.mod_lt _ hm⟩
  final s c := M.final (projectState hm s) c

private theorem project_embed (hm : 0 < m) (a : Fin N) (r : Fin m) :
    projectState hm (embedState a r) = a := by
  apply Fin.ext
  change (a.val * m + r.val) / m = a.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm,
    Nat.div_eq_of_lt r.isLt, Nat.zero_add]

private theorem clock_embed (hm : 0 < m) (a : Fin N) (r : Fin m) :
    clockState hm (embedState a r) = r := by
  apply Fin.ext
  change (a.val * m + r.val) % m = r.val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]

private theorem step_projection (hm : 0 < m) (M : DFA N)
    (s : Fin (N * m)) (q : Nat) :
    projectState hm ((withLengthMod m hm M).step s q) =
      M.step (projectState hm s) q := by
  exact project_embed hm _ _

theorem run_erasure (hm : 0 < m) (M : DFA N)
    (s : Fin (N * m)) (xs : List Nat) :
    projectState hm ((withLengthMod m hm M).run s xs) =
      M.run (projectState hm s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_projection] using
        ih ((withLengthMod m hm M).step s q)

theorem acceptance_iff (hm : 0 < m) (M : DFA N) (w : Word) :
    (withLengthMod m hm M).accepts w ↔ M.accepts w := by
  change M.final
    (projectState hm ((withLengthMod m hm M).run (withLengthMod m hm M).start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [run_erasure]
  have hp : projectState hm (withLengthMod m hm M).start = M.start := by
    apply Fin.ext
    exact Nat.zero_div m
  rw [hp]

private theorem clock_step (hm : 0 < m) (M : DFA N)
    (s : Fin (N * m)) (q : Nat) :
    (clockState hm ((withLengthMod m hm M).step s q)).val =
      ((clockState hm s).val + 1) % m := by
  change (clockState hm (embedState (M.step (projectState hm s) q)
    ⟨((clockState hm s).val + 1) % m, Nat.mod_lt _ hm⟩)).val = _
  rw [clock_embed]

theorem clock_run (hm : 0 < m) (M : DFA N)
    (s : Fin (N * m)) (xs : List Nat) :
    (clockState hm ((withLengthMod m hm M).run s xs)).val =
      ((clockState hm s).val + xs.length) % m := by
  induction xs generalizing s with
  | nil =>
      change (clockState hm s).val = ((clockState hm s).val + 0) % m
      rw [Nat.add_zero, Nat.mod_eq_of_lt (clockState hm s).isLt]
  | cons q xs ih =>
      rw [DFA.run_cons, ih, clock_step]
      change ((((clockState hm s).val + 1) % m) + xs.length) % m =
        ((clockState hm s).val + (xs.length + 1)) % m
      calc
        ((((clockState hm s).val + 1) % m) + xs.length) % m =
            ((((clockState hm s).val + 1) % m) % m + xs.length % m) % m :=
          Nat.add_mod _ _ _
        _ = (((clockState hm s).val + 1) % m + xs.length % m) % m := by
          rw [Nat.mod_mod]
        _ = ((clockState hm s).val + 1 + xs.length) % m :=
          (Nat.add_mod _ _ _).symm
        _ = ((clockState hm s).val + (xs.length + 1)) % m := by
          rw [Nat.add_assoc, Nat.add_comm 1 xs.length]

theorem length_from_start (hm : 0 < m) (M : DFA N) (xs : List Nat) :
    (clockState hm ((withLengthMod m hm M).run (withLengthMod m hm M).start xs)).val =
      xs.length % m := by
  simpa only [clockState, DFA.start, Nat.zero_mod, Nat.zero_add] using
    clock_run hm M (withLengthMod m hm M).start xs

theorem lengths_distinguish (hm : 0 < m) (M : DFA N) (xs ys : List Nat)
    (hne : xs.length % m ≠ ys.length % m) :
    (withLengthMod m hm M).run (withLengthMod m hm M).start xs ≠
      (withLengthMod m hm M).run (withLengthMod m hm M).start ys := by
  intro he
  exact hne ((length_from_start hm M xs).symm.trans
    ((congrArg (fun s => (clockState hm s).val) he).trans
      (length_from_start hm M ys)))

theorem current_aliases_separated (M : DFA N) :
    ((withLengthMod 3 (by decide) M).run (withLengthMod 3 (by decide) M).start
        [7, 14, 7, 2, 3, 9, 13] ≠
      (withLengthMod 3 (by decide) M).run (withLengthMod 3 (by decide) M).start
        [7, 14, 7, 2, 3, 9, 9, 9, 13]) ∧
    ((withLengthMod 3 (by decide) M).run (withLengthMod 3 (by decide) M).start
        [16, 16, 4, 13, 7, 0, 0, 18, 0, 8] ≠
      (withLengthMod 3 (by decide) M).run (withLengthMod 3 (by decide) M).start
        [16, 16, 4, 2, 0, 8]) ∧
    ((withLengthMod 3 (by decide) M).run (withLengthMod 3 (by decide) M).start
        [7, 14, 11, 6, 2, 8] ≠
      (withLengthMod 3 (by decide) M).run (withLengthMod 3 (by decide) M).start
        [7, 14, 7, 2, 3, 9, 13, 2]) := by
  exact ⟨lengths_distinguish (m := 3) (by decide) M _ _ (by decide),
    lengths_distinguish (m := 3) (by decide) M _ _ (by decide),
    lengths_distinguish (m := 3) (by decide) M _ _ (by decide)⟩

theorem original196_invariant_lifts (hm : 0 < m) (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    Agent104.DFASafety.FinitePrefixCertificate.Closed (withLengthMod m hm M) ∧
    Agent104.DFASafety.FinitePrefixCertificate.Safe (withLengthMod m hm M) ∧
    (withLengthMod m hm M).accepts ⟨[7], some 18⟩ := by
  refine ⟨?_, ?_, (acceptance_iff hm M _).mpr hseed⟩
  · intro L q hAd ha
    apply (acceptance_iff hm M _).mpr
    exact hc L q hAd ((acceptance_iff hm M _).mp ha)
  · intro L q hAd ha
    exact hs L q hAd ((acceptance_iff hm M _).mp ha)

#print axioms run_erasure
#print axioms acceptance_iff
#print axioms length_from_start
#print axioms current_aliases_separated
#print axioms original196_invariant_lifts
end Agent104.DFASafety.NativeRefinements.GenericLengthModuloMemory0001
