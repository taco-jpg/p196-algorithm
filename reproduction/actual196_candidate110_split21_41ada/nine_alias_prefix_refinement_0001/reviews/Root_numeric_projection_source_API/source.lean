import P196.FoldedDFAMonitor.NativeRefinements.NineAliasPrefixRefinement0001
import P196.FoldedDFAMonitor.NativeRefinements.RollingPair32FocusedCandidate0001

/-! Exact numeric application of the selective 398-state prefix refinement.
Every old rolling32 coordinate is recovered by projection. The unchanged
numeric fallback still lacks its separate typed-DFA correspondence; this
file supplies no Closed/Safe/original-seed invariant witness. -/
namespace Agent104.DFASafety.NativeRefinements.NineAliasTupleCandidate0001
open Agent104.DFASafety.NativeRefinements.PersistentPrefixRegister0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def states : Nat := PositiveTrieThirdProfileCandidate0001.states * 398 * 3 * 32

def baseState (q : Nat) : Nat := ((q / 32) / 3) / 398
def prefixTag (q : Nat) : Fin 398 :=
  ⟨((q / 32) / 3) % 398, Nat.mod_lt _ (by decide)⟩
def lengthTag (q : Nat) : Fin 3 :=
  ⟨(q / 32) % 3, Nat.mod_lt _ (by decide)⟩
def suffixTag (q : Nat) : Fin 32 :=
  ⟨q % 32, Nat.mod_lt _ (by decide)⟩
def nextLength (l : Fin 3) : Fin 3 :=
  ⟨(l.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def pack (b : Nat) (p : Fin 398) (l : Fin 3) (s : Fin 32) : Nat :=
  32 * (3 * (398 * b + p.val) + l.val) + s.val

def oldPack (b : Nat) (p : Fin 385) (l : Fin 3) (s : Fin 32) : Nat :=
  32 * (3 * (385 * b + p.val) + l.val) + s.val

def projectOld (q : Nat) : Nat :=
  oldPack (baseState q) (NineAliasPrefixRefinement0001.projectTag (prefixTag q))
    (lengthTag q) (suffixTag q)

def step (q symbol : Nat) : Nat :=
  pack (PositiveTrieThirdProfileCandidate0001.step (baseState q) symbol)
    (NineAliasPrefixRefinement0001.advanceTag (prefixTag q) (label symbol))
    (nextLength (lengthTag q))
    (RollingPairResidueMemory32_0001.advanceTag (suffixTag q) symbol)

def run : Nat → List Nat → Nat
  | q, [] => q
  | q, a :: xs => run (step q a) xs

private theorem base_pack (b : Nat) (p : Fin 398) (l : Fin 3) (s : Fin 32) :
    baseState (pack b p l s) = b := by
  have hp := p.isLt
  have hl := l.isLt
  have hs := s.isLt
  unfold baseState pack
  omega

private theorem prefix_pack (b : Nat) (p : Fin 398) (l : Fin 3) (s : Fin 32) :
    prefixTag (pack b p l s) = p := by
  apply Fin.ext
  have hp := p.isLt
  have hl := l.isLt
  have hs := s.isLt
  change (((32 * (3 * (398 * b + p.val) + l.val) + s.val) / 32) / 3) % 398 = p.val
  omega

private theorem length_pack (b : Nat) (p : Fin 398) (l : Fin 3) (s : Fin 32) :
    lengthTag (pack b p l s) = l := by
  apply Fin.ext
  have hl := l.isLt
  have hs := s.isLt
  change ((32 * (3 * (398 * b + p.val) + l.val) + s.val) / 32) % 3 = l.val
  omega

private theorem suffix_pack (b : Nat) (p : Fin 398) (l : Fin 3) (s : Fin 32) :
    suffixTag (pack b p l s) = s := by
  apply Fin.ext
  have hs := s.isLt
  change (32 * (3 * (398 * b + p.val) + l.val) + s.val) % 32 = s.val
  omega

private theorem project_pack (b : Nat) (p : Fin 398) (l : Fin 3) (s : Fin 32) :
    projectOld (pack b p l s) =
      oldPack b (NineAliasPrefixRefinement0001.projectTag p) l s := by
  simp only [projectOld, base_pack, prefix_pack, length_pack, suffix_pack]

/-- The finite old register and the unchanged old numeric register use
the same normalized label. No old transition table is rechecked. -/
theorem old_register_numeric_correspondence (t : Fin 385) (a : Nat) :
    (AdaptiveThirdPrefixRegister0001.advanceFocusedTag t (label a)).val =
      LengthThreeFocusedPrefixCandidate0001.advanceTag t.val a := by
  by_cases h184 : t.val = 184
  · simp [AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
      LengthThreeFocusedPrefixCandidate0001.advanceTag, h184, label]
  · by_cases h347 : t.val = 347
    · simp [AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
        LengthThreeFocusedPrefixCandidate0001.advanceTag, h347, label]
    · by_cases h0 : t.val = 0
      · simp [AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
          LengthThreeFocusedPrefixCandidate0001.advanceTag,
          PersistentPrefixRegister0001.advanceTag, h0, label]
      · by_cases h20 : t.val < 20
        · have h381 : t.val < 381 := by omega
          simp [AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
            LengthThreeFocusedPrefixCandidate0001.advanceTag,
            PersistentPrefixRegister0001.advanceTag, h184, h347, h0, h20, h381, label]
        · by_cases h381 : t.val < 381
          · simp [AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
              LengthThreeFocusedPrefixCandidate0001.advanceTag,
              PersistentPrefixRegister0001.advanceTag, h184, h347, h0, h20, h381, label]
          · simp [AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
              LengthThreeFocusedPrefixCandidate0001.advanceTag,
              PersistentPrefixRegister0001.advanceTag, h184, h347, h0, h20, h381, label]

private theorem old_base (b : Nat) (p : Fin 385) (l : Fin 3) (s : Fin 32) :
    LengthThreeFocusedPrefixCandidate0001.project
      (RollingPair32FocusedCandidate0001.project (oldPack b p l s)) = b := by
  have hp := p.isLt
  have hl := l.isLt
  have hs := s.isLt
  unfold LengthThreeFocusedPrefixCandidate0001.project
    RollingPair32FocusedCandidate0001.project oldPack
  omega

private theorem old_prefix (b : Nat) (p : Fin 385) (l : Fin 3) (s : Fin 32) :
    LengthThreeFocusedPrefixCandidate0001.tag
      (RollingPair32FocusedCandidate0001.project (oldPack b p l s)) = p.val := by
  have hp := p.isLt
  have hl := l.isLt
  have hs := s.isLt
  unfold LengthThreeFocusedPrefixCandidate0001.tag
    RollingPair32FocusedCandidate0001.project oldPack
  omega

private theorem old_length (b : Nat) (p : Fin 385) (l : Fin 3) (s : Fin 32) :
    LengthThreeFocusedPrefixCandidate0001.clock
      (RollingPair32FocusedCandidate0001.project (oldPack b p l s)) = l.val := by
  have hl := l.isLt
  have hs := s.isLt
  unfold LengthThreeFocusedPrefixCandidate0001.clock
    RollingPair32FocusedCandidate0001.project oldPack
  omega

private theorem old_suffix (b : Nat) (p : Fin 385) (l : Fin 3) (s : Fin 32) :
    RollingPair32FocusedCandidate0001.tag (oldPack b p l s) = s := by
  apply Fin.ext
  have hs := s.isLt
  change (32 * (3 * (385 * b + p.val) + l.val) + s.val) % 32 = s.val
  omega

private theorem old_step_oldPack (b : Nat) (p : Fin 385)
    (l : Fin 3) (s : Fin 32) (a : Nat) :
    RollingPair32FocusedCandidate0001.step (oldPack b p l s) a =
      oldPack (PositiveTrieThirdProfileCandidate0001.step b a)
        (AdaptiveThirdPrefixRegister0001.advanceFocusedTag p (label a))
        (nextLength l) (RollingPairResidueMemory32_0001.advanceTag s a) := by
  unfold RollingPair32FocusedCandidate0001.step LengthThreeFocusedPrefixCandidate0001.step
  rw [old_base, old_prefix, old_length, old_suffix, ← old_register_numeric_correspondence]
  rfl

theorem step_projection (q a : Nat) :
    projectOld (step q a) =
      RollingPair32FocusedCandidate0001.step (projectOld q) a := by
  unfold step
  rw [project_pack, NineAliasPrefixRefinement0001.next_projection]
  exact (old_step_oldPack (baseState q)
    (NineAliasPrefixRefinement0001.projectTag (prefixTag q))
    (lengthTag q) (suffixTag q) a).symm

theorem run_projection (q : Nat) (xs : List Nat) :
    projectOld (run q xs) =
      RollingPair32FocusedCandidate0001.run (projectOld q) xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
      simpa only [run, RollingPair32FocusedCandidate0001.run, step_projection]
        using ih (step q a)

theorem old_distinctions_preserved (xs ys : List Nat)
    (h : RollingPair32FocusedCandidate0001.run 0 xs ≠
      RollingPair32FocusedCandidate0001.run 0 ys) :
    run 0 xs ≠ run 0 ys := by
  intro he
  apply h
  have hp := congrArg projectOld he
  simpa only [run_projection] using hp

theorem prefix_run (q : Nat) (xs : List Nat) :
    prefixTag (run q xs) =
      memoryRun NineAliasPrefixRefinement0001.refinedRegister (prefixTag q) xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
      change prefixTag (run (step q a) xs) =
        memoryRun NineAliasPrefixRefinement0001.refinedRegister
          (NineAliasPrefixRefinement0001.advanceTag (prefixTag q) (label a)) xs
      rw [ih]
      unfold step
      rw [prefix_pack]

theorem prefix_distinction_lifts (xs ys : List Nat)
    (h : memoryRun NineAliasPrefixRefinement0001.refinedRegister ⟨0, by decide⟩ xs ≠
      memoryRun NineAliasPrefixRefinement0001.refinedRegister ⟨0, by decide⟩ ys) :
    run 0 xs ≠ run 0 ys := by
  intro he
  apply h
  have hp := congrArg prefixTag he
  simpa only [prefix_run] using hp

theorem saved_aliases_separated (p : List Nat × List Nat)
    (hp : p ∈ NineAliasPrefixRefinement0001.savedAliases) :
    run 0 p.1 ≠ run 0 p.2 := by
  have hc := List.all_eq_true.mp
    NineAliasPrefixRefinement0001.saved_aliases_separated p hp
  exact prefix_distinction_lifts p.1 p.2 (of_decide_eq_true hc)

theorem exact_capacity : states = 1198062178275840 := by
  have h := LengthThreeFocusedPrefixCandidate0001.exact_capacity
  unfold LengthThreeFocusedPrefixCandidate0001.states at h
  unfold states
  omega

theorem step_bound (q a : Nat)
    (hbase : PositiveTrieThirdProfileCandidate0001.step (baseState q) a <
      PositiveTrieThirdProfileCandidate0001.states) : step q a < states := by
  have hp := (NineAliasPrefixRefinement0001.advanceTag (prefixTag q) (label a)).isLt
  have hl := (nextLength (lengthTag q)).isLt
  have hs := (RollingPairResidueMemory32_0001.advanceTag (suffixTag q) a).isLt
  unfold step pack states
  omega

theorem component_bounds (q : Nat) (center : Fin 11) (hq : q < states) :
    q < 9007199254740992 ∧ center.val < 9007199254740992 := by
  have hs := exact_capacity
  have hc := center.isLt
  omega

#print axioms old_register_numeric_correspondence
#print axioms run_projection
#print axioms old_distinctions_preserved
#print axioms saved_aliases_separated
#print axioms component_bounds
end Agent104.DFASafety.NativeRefinements.NineAliasTupleCandidate0001
