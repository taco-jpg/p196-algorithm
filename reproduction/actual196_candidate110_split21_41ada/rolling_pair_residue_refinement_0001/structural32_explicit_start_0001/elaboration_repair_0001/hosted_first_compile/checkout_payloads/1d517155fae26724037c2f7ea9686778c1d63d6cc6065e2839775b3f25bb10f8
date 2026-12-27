import P196.FoldedDFAMonitor.NativeRefinements.RollingPairResidueMemory0001

/-! A 32-state suffix register refining the unchanged 16-state register.
The tag is 8 * previous_mod4 + last_mod8. Projection forgets only the high
bit of the last residue. Theorems concern every Nat label and every Word;
copied finals preserve language. No concrete numeric DFA correspondence,
physical transition, accepting invariant witness, or search is supplied. -/
namespace Agent104.DFASafety.NativeRefinements.RollingPairResidueMemory32_0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
variable {N : Nat}

def advanceTag (t : Fin 32) (a : Nat) : Fin 32 :=
  ⟨8 * (t.val % 4) + a % 8, by
    have ht := Nat.mod_lt t.val (by decide : 0 < 4)
    have ha := Nat.mod_lt a (by decide : 0 < 8)
    omega⟩

def projectTag (t : Fin 32) : Fin 16 :=
  ⟨4 * (t.val / 8) + t.val % 4, by
    have ht := t.isLt
    have hm := Nat.mod_lt t.val (by decide : 0 < 4)
    omega⟩

theorem register_step_projection (t : Fin 32) (a : Nat) :
    projectTag (advanceTag t a) =
      ⟨RollingPairResidueMemory0001.advanceTag (projectTag t).val a,
        RollingPairResidueMemory0001.advanceTag_lt _ _⟩ := by
  apply Fin.ext
  change
    4 * ((8 * (t.val % 4) + a % 8) / 8) +
      (8 * (t.val % 4) + a % 8) % 4 =
    4 * ((4 * (t.val / 8) + t.val % 4) % 4) + a % 4
  omega

def embedState (q : Fin N) (t : Fin 32) : Fin (N * 32) :=
  ⟨q.val * 32 + t.val, by
    have hq := q.isLt
    have ht := t.isLt
    omega⟩

def baseState (s : Fin (N * 32)) : Fin N :=
  ⟨s.val / 32, by have hs := s.isLt; omega⟩

def tag (s : Fin (N * 32)) : Fin 32 :=
  ⟨s.val % 32, Nat.mod_lt _ (by decide)⟩

def projectState (s : Fin (N * 32)) : Fin (N * 16) :=
  RollingPairResidueMemory0001.embedState (baseState s) (projectTag (tag s))

def withRollingPair32 (M : DFA N) : DFA (N * 32) where
  positive := Nat.mul_pos M.positive (by decide)
  step s a := embedState (M.step (baseState s) a) (advanceTag (tag s) a)
  final s c := M.final (baseState s) c

private theorem base_embed (q : Fin N) (t : Fin 32) :
    baseState (embedState q t) = q := by
  apply Fin.ext
  change (q.val * 32 + t.val) / 32 = q.val
  have ht := t.isLt
  omega

private theorem tag_embed (q : Fin N) (t : Fin 32) :
    tag (embedState q t) = t := by
  apply Fin.ext
  change (q.val * 32 + t.val) % 32 = t.val
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.isLt]

private theorem project_embed (q : Fin N) (t : Fin 32) :
    projectState (embedState q t) =
      RollingPairResidueMemory0001.embedState q (projectTag t) := by
  simp only [projectState, base_embed, tag_embed]

private theorem base_project (s : Fin (N * 32)) :
    RollingPairResidueMemory0001.projectState (projectState s) =
      baseState s := by
  apply Fin.ext
  change
    ((baseState s).val * 16 + (projectTag (tag s)).val) / 16 =
      (baseState s).val
  have ht := (projectTag (tag s)).isLt
  omega

private theorem projected_tag (s : Fin (N * 32)) :
    RollingPairResidueMemory0001.tag (projectState s) =
      (projectTag (tag s)).val := by
  change
    ((baseState s).val * 16 + (projectTag (tag s)).val) % 16 =
      (projectTag (tag s)).val
  rw [Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (projectTag (tag s)).isLt]

theorem step_projection (M : DFA N) (s : Fin (N * 32)) (a : Nat) :
    projectState ((withRollingPair32 M).step s a) =
      (RollingPairResidueMemory0001.withRollingPair M).step
        (projectState s) a := by
  change
    projectState (embedState (M.step (baseState s) a) (advanceTag (tag s) a)) =
      RollingPairResidueMemory0001.embedState
        (M.step (RollingPairResidueMemory0001.projectState (projectState s)) a)
        ⟨RollingPairResidueMemory0001.advanceTag
            (RollingPairResidueMemory0001.tag (projectState s)) a,
          RollingPairResidueMemory0001.advanceTag_lt _ _⟩
  rw [project_embed, base_project, projected_tag]
  exact congrArg (RollingPairResidueMemory0001.embedState
    (M.step (baseState s) a)) (register_step_projection (tag s) a)

theorem run_projection (M : DFA N) (s : Fin (N * 32)) (xs : List Nat) :
    projectState ((withRollingPair32 M).run s xs) =
      (RollingPairResidueMemory0001.withRollingPair M).run
        (projectState s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
      simpa only [DFA.run_cons, step_projection] using
        ih ((withRollingPair32 M).step s a)

private theorem project_start (M : DFA N) :
    projectState (withRollingPair32 M).start =
      (RollingPairResidueMemory0001.withRollingPair M).start := by
  apply Fin.ext
  change (0 / 32) * 16 + (4 * ((0 % 32) / 8) + (0 % 32) % 4) = 0
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]

theorem run_erasure (M : DFA N) (s : Fin (N * 32)) (xs : List Nat) :
    baseState ((withRollingPair32 M).run s xs) =
      M.run (baseState s) xs := by
  calc
    baseState ((withRollingPair32 M).run s xs) =
        RollingPairResidueMemory0001.projectState
          (projectState ((withRollingPair32 M).run s xs)) :=
      (base_project _).symm
    _ = RollingPairResidueMemory0001.projectState
        ((RollingPairResidueMemory0001.withRollingPair M).run
          (projectState s) xs) := by rw [run_projection]
    _ = M.run
        (RollingPairResidueMemory0001.projectState (projectState s)) xs :=
      RollingPairResidueMemory0001.run_erasure M (projectState s) xs
    _ = M.run (baseState s) xs := by rw [base_project]

theorem acceptance_old_iff (M : DFA N) (w : Word) :
    (withRollingPair32 M).accepts w ↔
      (RollingPairResidueMemory0001.withRollingPair M).accepts w := by
  have hr := congrArg RollingPairResidueMemory0001.projectState
    (run_projection M (withRollingPair32 M).start w.pairs)
  rw [base_project, project_start] at hr
  change
    M.final (baseState ((withRollingPair32 M).run
      (withRollingPair32 M).start w.pairs)) w.center = true ↔
    M.final (RollingPairResidueMemory0001.projectState
      ((RollingPairResidueMemory0001.withRollingPair M).run
        (RollingPairResidueMemory0001.withRollingPair M).start w.pairs))
      w.center = true
  rw [hr]

theorem acceptance_iff (M : DFA N) (w : Word) :
    (withRollingPair32 M).accepts w ↔ M.accepts w :=
  (acceptance_old_iff M w).trans
    (RollingPairResidueMemory0001.acceptance_iff M w)

theorem old_distinctions_preserved (M : DFA N) (xs ys : List Nat)
    (hne : (RollingPairResidueMemory0001.withRollingPair M).run
        (RollingPairResidueMemory0001.withRollingPair M).start xs ≠
      (RollingPairResidueMemory0001.withRollingPair M).run
        (RollingPairResidueMemory0001.withRollingPair M).start ys) :
    (withRollingPair32 M).run (withRollingPair32 M).start xs ≠
      (withRollingPair32 M).run (withRollingPair32 M).start ys := by
  intro he
  apply hne
  have hp := congrArg projectState he
  simpa only [run_projection, project_start] using hp

theorem old_aliases_separated (M : DFA N) (xs ys : List Nat)
    (hmem : (xs, ys) ∈ RollingPairResidueMemory0001.savedAliasPairs) :
    (withRollingPair32 M).run (withRollingPair32 M).start xs ≠
      (withRollingPair32 M).run (withRollingPair32 M).start ys :=
  old_distinctions_preserved M xs ys
    (RollingPairResidueMemory0001.current_aliases_separated M xs ys hmem)

def newAliasLeft : Word := ⟨[13, 0, 9, 8, 12], some 8⟩
def newAliasRight : Word := ⟨[13, 0, 13, 8, 8], some 8⟩

theorem new_alias_mod4_equal :
    newAliasLeft.pairs.map (fun a => a % 4) =
      newAliasRight.pairs.map (fun a => a % 4) := by
  rfl

private theorem tag_step (M : DFA N) (s : Fin (N * 32)) (a : Nat) :
    tag ((withRollingPair32 M).step s a) = advanceTag (tag s) a := by
  exact tag_embed _ _

theorem new_alias_separated (M : DFA N) :
    (withRollingPair32 M).run (withRollingPair32 M).start newAliasLeft.pairs ≠
      (withRollingPair32 M).run (withRollingPair32 M).start
        newAliasRight.pairs := by
  intro he
  have ht := congrArg (fun s => (tag s).val) he
  simp only [newAliasLeft, newAliasRight, DFA.run_cons, DFA.run_nil,
    tag_step] at ht
  simp only [advanceTag, tag, DFA.start] at ht
  omega

theorem original196_invariant_lifts (M : DFA N)
    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)
    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    Agent104.DFASafety.FinitePrefixCertificate.Closed (withRollingPair32 M) ∧
    Agent104.DFASafety.FinitePrefixCertificate.Safe (withRollingPair32 M) ∧
    (withRollingPair32 M).accepts ⟨[7], some 18⟩ := by
  obtain ⟨hc16, hs16, hseed16⟩ :=
    RollingPairResidueMemory0001.original196_invariant_lifts M hc hs hseed
  refine ⟨?_, ?_, (acceptance_old_iff M _).mpr hseed16⟩
  · intro L q hAd ha
    exact (acceptance_old_iff M _).mpr
      (hc16 L q hAd ((acceptance_old_iff M _).mp ha))
  · intro L q hAd ha
    exact hs16 L q hAd ((acceptance_old_iff M _).mp ha)

#print axioms register_step_projection
#print axioms run_projection
#print axioms run_erasure
#print axioms acceptance_iff
#print axioms old_distinctions_preserved
#print axioms new_alias_separated
#print axioms original196_invariant_lifts
end Agent104.DFASafety.NativeRefinements.RollingPairResidueMemory32_0001
