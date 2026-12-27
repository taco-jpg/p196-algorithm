import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! A rolling two-label residue register for the saved focused385 rejection.
The wrapper retains the last two pair-label residues modulo four, padded
with initial zeroes. Projection preserves the entire original DFA language,
including every terminal center. Copying finals does not repair a language.
The new alias certificate concerns only the eight saved quotient collisions;
it evaluates no physical transition and makes no original-196 orbit claim. -/
namespace Agent104.DFASafety.NativeRefinements.RollingPairResidueMemory0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
variable {N : Nat}

def advanceTag (t q : Nat) : Nat := 4 * (t % 4) + q % 4

theorem advanceTag_lt (t q : Nat) : advanceTag t q < 16 := by
  have ht := Nat.mod_lt t (by decide : 0 < 4)
  have hq := Nat.mod_lt q (by decide : 0 < 4)
  unfold advanceTag
  omega

def memoryRun : Nat → List Nat → Nat
  | t, [] => t
  | t, q :: xs => memoryRun (advanceTag t q) xs

theorem memoryRun_append (t : Nat) (xs ys : List Nat) :
    memoryRun t (xs ++ ys) = memoryRun (memoryRun t xs) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons q xs ih =>
      simpa only [List.cons_append, memoryRun] using ih (advanceTag t q)

theorem memoryRun_last_two (t : Nat) (xs : List Nat) (a b : Nat) :
    memoryRun t (xs ++ [a, b]) = 4 * (a % 4) + b % 4 := by
  rw [memoryRun_append]
  simp [memoryRun, advanceTag, Nat.add_mod, Nat.mul_mod]

def embedState (a : Fin N) (t : Fin 16) : Fin (N * 16) :=
  ⟨a.val * 16 + t.val, by
    have ha := a.isLt
    have ht := t.isLt
    omega⟩

def projectState (s : Fin (N * 16)) : Fin N :=
  ⟨s.val / 16, by have hs := s.isLt; omega⟩

def tag (s : Fin (N * 16)) : Nat := s.val % 16

def withRollingPair (M : DFA N) : DFA (N * 16) where
  positive := Nat.mul_pos M.positive (by decide)
  step s q := embedState (M.step (projectState s) q)
    ⟨advanceTag (tag s) q, advanceTag_lt _ _⟩
  final s c := M.final (projectState s) c

private theorem project_embed (a : Fin N) (t : Fin 16) :
    projectState (embedState a t) = a := by
  apply Fin.ext
  change (a.val * 16 + t.val) / 16 = a.val
  have ht := t.isLt
  omega

private theorem tag_embed (a : Fin N) (t : Fin 16) :
    tag (embedState a t) = t.val := by
  change (a.val * 16 + t.val) % 16 = t.val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.isLt]

private theorem step_projection (M : DFA N) (s : Fin (N * 16)) (q : Nat) :
    projectState ((withRollingPair M).step s q) =
      M.step (projectState s) q := by
  exact project_embed _ _

private theorem tag_step (M : DFA N) (s : Fin (N * 16)) (q : Nat) :
    tag ((withRollingPair M).step s q) = advanceTag (tag s) q := by
  exact tag_embed _ _

theorem run_erasure (M : DFA N) (s : Fin (N * 16)) (xs : List Nat) :
    projectState ((withRollingPair M).run s xs) =
      M.run (projectState s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, step_projection] using
        ih ((withRollingPair M).step s q)

theorem tag_run (M : DFA N) (s : Fin (N * 16)) (xs : List Nat) :
    tag ((withRollingPair M).run s xs) = memoryRun (tag s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
      simpa only [DFA.run_cons, memoryRun, tag_step] using
        ih ((withRollingPair M).step s q)

theorem tag_from_start (M : DFA N) (xs : List Nat) :
    tag ((withRollingPair M).run (withRollingPair M).start xs) =
      memoryRun 0 xs := by
  simpa only [tag, DFA.start, Nat.zero_mod] using
    tag_run M (withRollingPair M).start xs

theorem last_two_from_start (M : DFA N) (xs : List Nat) (a b : Nat) :
    tag ((withRollingPair M).run (withRollingPair M).start (xs ++ [a, b])) =
      4 * (a % 4) + b % 4 := by
  rw [tag_from_start, memoryRun_last_two]

theorem acceptance_iff (M : DFA N) (w : Word) :
    (withRollingPair M).accepts w ↔ M.accepts w := by
  change M.final
    (projectState ((withRollingPair M).run (withRollingPair M).start w.pairs))
    w.center = true ↔ M.final (M.run M.start w.pairs) w.center = true
  rw [run_erasure]
  have hp : projectState (withRollingPair M).start = M.start := by
    apply Fin.ext
    change 0 / 16 = 0
    exact Nat.zero_div 16
  rw [hp]

theorem residues_distinguish (M : DFA N) (xs ys : List Nat)
    (hne : memoryRun 0 xs ≠ memoryRun 0 ys) :
    (withRollingPair M).run (withRollingPair M).start xs ≠
      (withRollingPair M).run (withRollingPair M).start ys := by
  intro he
  have htag := congrArg tag he
  rw [tag_from_start, tag_from_start] at htag
  exact hne htag

def savedAliasPairs : List (List Nat × List Nat) :=
  [([17,4,11,1,9,6,5,13,10,6,18,18], [17,4,11,1,9,6,5,13,11,0,9,5]),
   ([8,12,6,3,10,15,11,9,6,2,9,14], [8,12,6,8,8,18]),
   ([17,4,13,16,17,17], [17,4,13,7,8,17]),
   ([8,12,8,11,15,16,10], [8,12,5,7,9,12,0]),
   ([17,4,11,15,9,4,1], [17,4,13,7,8,2,1]),
   ([17,4,18,3,12,1,7], [17,4,14,16,8,8,13]),
   ([8,12,9,12,15,16,12,8], [8,12,9,13,14,14,13,9]),
   ([17,5,0,8,10,10,8,0], [17,5])]

theorem saved_alias_residues_checked :
    savedAliasPairs.all (fun p => decide (memoryRun 0 p.1 ≠ memoryRun 0 p.2)) =
      true := by
  decide +kernel

theorem current_aliases_separated (M : DFA N) (xs ys : List Nat)
    (hmem : (xs, ys) ∈ savedAliasPairs) :
    (withRollingPair M).run (withRollingPair M).start xs ≠
      (withRollingPair M).run (withRollingPair M).start ys := by
  apply residues_distinguish
  exact of_decide_eq_true (List.all_eq_true.mp saved_alias_residues_checked
    (xs, ys) hmem)

theorem original196_invariant_lifts (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    Agent104.DFASafety.FinitePrefixCertificate.Closed (withRollingPair M) ∧
    Agent104.DFASafety.FinitePrefixCertificate.Safe (withRollingPair M) ∧
    (withRollingPair M).accepts ⟨[7], some 18⟩ := by
  refine ⟨?_, ?_, (acceptance_iff M _).mpr hseed⟩
  · intro L q hAd ha
    apply (acceptance_iff M _).mpr
    exact hc L q hAd ((acceptance_iff M _).mp ha)
  · intro L q hAd ha
    exact hs L q hAd ((acceptance_iff M _).mp ha)

#print axioms run_erasure
#print axioms acceptance_iff
#print axioms last_two_from_start
#print axioms current_aliases_separated
#print axioms original196_invariant_lifts
end Agent104.DFASafety.NativeRefinements.RollingPairResidueMemory0001
