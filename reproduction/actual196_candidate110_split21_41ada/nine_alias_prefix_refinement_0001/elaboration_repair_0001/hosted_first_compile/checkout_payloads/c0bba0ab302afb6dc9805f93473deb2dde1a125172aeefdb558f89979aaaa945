import P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001

/-! A selective persistent refinement of the old 385-state prefix register.
Thirteen new tags distinguish the nine saved aliases from the retired
rolling32 candidate. The old register and every old distinction are kept
by an explicit transition homomorphism. This file checks no physical step
and claims no accepting invariant for original 196. -/
namespace Agent104.DFASafety.NativeRefinements.NineAliasPrefixRefinement0001
open Agent104.DFASafety.NativeRefinements.PersistentPrefixRegister0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def embedTag (tag : Fin 385) : Fin 398 :=
  ⟨tag.val, by have h := tag.isLt; omega⟩

def projectTag (tag : Fin 398) : Fin 385 :=
  if h : tag.val < 385 then ⟨tag.val, h⟩
  else if tag.val = 385 then ⟨383, by decide⟩
  else if tag.val = 386 then ⟨381, by decide⟩
  else if tag.val < 389 then ⟨180, by decide⟩
  else if tag.val < 391 then ⟨144, by decide⟩
  else if tag.val < 394 then ⟨340, by decide⟩
  else if tag.val < 396 then ⟨267, by decide⟩
  else ⟨100, by decide⟩

def advanceTag (tag : Fin 398) (a : Fin 19) : Fin 398 :=
  if tag.val = 184 ∧ a.val = 14 then ⟨386, by decide⟩
  else if tag.val = 347 ∧ a.val = 13 then ⟨385, by decide⟩
  else if tag.val = 180 then
    if a.val = 4 then ⟨387, by decide⟩ else ⟨388, by decide⟩
  else if tag.val = 144 then
    if a.val = 3 then ⟨389, by decide⟩ else ⟨390, by decide⟩
  else if tag.val = 340 then
    if a.val = 4 then ⟨391, by decide⟩ else ⟨392, by decide⟩
  else if tag.val = 267 then
    if a.val = 11 then ⟨394, by decide⟩ else ⟨395, by decide⟩
  else if tag.val = 100 then
    if a.val = 7 then ⟨396, by decide⟩ else ⟨397, by decide⟩
  else if tag.val = 391 then
    if a.val = 9 then ⟨393, by decide⟩ else ⟨392, by decide⟩
  else if h : tag.val < 385 then
    embedTag (AdaptiveThirdPrefixRegister0001.advanceFocusedTag ⟨tag.val, h⟩ a)
  else tag

private theorem project_embedTag (tag : Fin 385) :
    projectTag (embedTag tag) = tag := by
  apply Fin.ext
  have h := tag.isLt
  simp [projectTag, embedTag, h]

private theorem projected_new_tag_fixed (tag : Fin 398) (a : Fin 19)
    (h : ¬ tag.val < 385) :
    AdaptiveThirdPrefixRegister0001.advanceFocusedTag (projectTag tag) a =
      projectTag tag := by
  by_cases h385 : tag.val = 385
  · simp [projectTag, h, h385, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
      PersistentPrefixRegister0001.advanceTag] <;> rfl
  · by_cases h386 : tag.val = 386
    · simp [projectTag, h, h385, h386, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
        PersistentPrefixRegister0001.advanceTag] <;> rfl
    · by_cases h389 : tag.val < 389
      · simp [projectTag, h, h385, h386, h389, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
          PersistentPrefixRegister0001.advanceTag] <;> rfl
      · by_cases h391 : tag.val < 391
        · simp [projectTag, h, h385, h386, h389, h391,
            AdaptiveThirdPrefixRegister0001.advanceFocusedTag, PersistentPrefixRegister0001.advanceTag] <;> rfl
        · by_cases h394 : tag.val < 394
          · simp [projectTag, h, h385, h386, h389, h391, h394,
              AdaptiveThirdPrefixRegister0001.advanceFocusedTag, PersistentPrefixRegister0001.advanceTag] <;> rfl
          · by_cases h396 : tag.val < 396
            · simp [projectTag, h, h385, h386, h389, h391, h394, h396,
                AdaptiveThirdPrefixRegister0001.advanceFocusedTag, PersistentPrefixRegister0001.advanceTag] <;> rfl
            · simp [projectTag, h, h385, h386, h389, h391, h394, h396,
                AdaptiveThirdPrefixRegister0001.advanceFocusedTag, PersistentPrefixRegister0001.advanceTag] <;> rfl

theorem next_projection (tag : Fin 398) (a : Fin 19) :
    projectTag (advanceTag tag a) =
      AdaptiveThirdPrefixRegister0001.advanceFocusedTag (projectTag tag) a := by
  by_cases h184 : tag.val = 184
  · have ht : tag = (⟨184, by decide⟩ : Fin 398) := Fin.ext h184
    subst tag
    by_cases ha : a.val = 14
    · have he : a = (⟨14, by decide⟩ : Fin 19) := Fin.ext ha
      subst a
      rfl
    · simpa [advanceTag, ha] using
        project_embedTag (AdaptiveThirdPrefixRegister0001.advanceFocusedTag ⟨184, by decide⟩ a)
  · by_cases h347 : tag.val = 347
    · have ht : tag = (⟨347, by decide⟩ : Fin 398) := Fin.ext h347
      subst tag
      by_cases ha : a.val = 13
      · have he : a = (⟨13, by decide⟩ : Fin 19) := Fin.ext ha
        subst a
        rfl
      · simpa [advanceTag, ha] using
          project_embedTag (AdaptiveThirdPrefixRegister0001.advanceFocusedTag ⟨347, by decide⟩ a)
    · by_cases h180 : tag.val = 180
      · have ht : tag = (⟨180, by decide⟩ : Fin 398) := Fin.ext h180
        subst tag
        by_cases ha : a.val = 4
        · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
            PersistentPrefixRegister0001.advanceTag] <;> rfl
        · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
            PersistentPrefixRegister0001.advanceTag] <;> rfl
      · by_cases h144 : tag.val = 144
        · have ht : tag = (⟨144, by decide⟩ : Fin 398) := Fin.ext h144
          subst tag
          by_cases ha : a.val = 3
          · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
              PersistentPrefixRegister0001.advanceTag] <;> rfl
          · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
              PersistentPrefixRegister0001.advanceTag] <;> rfl
        · by_cases h340 : tag.val = 340
          · have ht : tag = (⟨340, by decide⟩ : Fin 398) := Fin.ext h340
            subst tag
            by_cases ha : a.val = 4
            · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
                PersistentPrefixRegister0001.advanceTag] <;> rfl
            · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
                PersistentPrefixRegister0001.advanceTag] <;> rfl
          · by_cases h267 : tag.val = 267
            · have ht : tag = (⟨267, by decide⟩ : Fin 398) := Fin.ext h267
              subst tag
              by_cases ha : a.val = 11
              · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
                  PersistentPrefixRegister0001.advanceTag] <;> rfl
              · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
                  PersistentPrefixRegister0001.advanceTag] <;> rfl
            · by_cases h100 : tag.val = 100
              · have ht : tag = (⟨100, by decide⟩ : Fin 398) := Fin.ext h100
                subst tag
                by_cases ha : a.val = 7
                · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
                    PersistentPrefixRegister0001.advanceTag] <;> rfl
                · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
                    PersistentPrefixRegister0001.advanceTag] <;> rfl
              · by_cases h391 : tag.val = 391
                · have ht : tag = (⟨391, by decide⟩ : Fin 398) := Fin.ext h391
                  subst tag
                  by_cases ha : a.val = 9
                  · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
                      PersistentPrefixRegister0001.advanceTag] <;> rfl
                  · simp [advanceTag, ha, projectTag, AdaptiveThirdPrefixRegister0001.advanceFocusedTag,
                      PersistentPrefixRegister0001.advanceTag] <;> rfl
                · by_cases hsmall : tag.val < 385
                  · have hn : advanceTag tag a = embedTag
                        (AdaptiveThirdPrefixRegister0001.advanceFocusedTag ⟨tag.val, hsmall⟩ a) := by
                      simp [advanceTag, h184, h347, h180, h144, h340, h267, h100, h391, hsmall]
                    rw [hn, project_embedTag]
                    simp [projectTag, hsmall]
                  · have hn : advanceTag tag a = tag := by
                      simp [advanceTag, h184, h347, h180, h144, h340, h267, h100, h391, hsmall]
                    rw [hn]
                    exact (projected_new_tag_fixed tag a hsmall).symm

def refinedRegister : PrefixRegister 2 398 where
  positive := by decide
  next := advanceTag
  view := fun tag => AdaptiveThirdPrefixRegister0001.focusedRegister.view (projectTag tag)
  initial_view := rfl
  stable_view := by
    intro tag
    exact AdaptiveThirdPrefixRegister0001.focusedRegister.stable_view (projectTag tag)
  next_view := by
    intro tag a
    change AdaptiveThirdPrefixRegister0001.focusedRegister.view
      (projectTag (advanceTag tag a)) =
        (AdaptiveThirdPrefixRegister0001.focusedRegister.view (projectTag tag) ++ [a.val]).take 2
    rw [next_projection]
    exact AdaptiveThirdPrefixRegister0001.focusedRegister.next_view (projectTag tag) a

theorem memory_projection (tag : Fin 398) (xs : List Nat) :
    projectTag (memoryRun refinedRegister tag xs) =
      memoryRun AdaptiveThirdPrefixRegister0001.focusedRegister (projectTag tag) xs := by
  induction xs generalizing tag with
  | nil => rfl
  | cons q xs ih =>
      change projectTag (memoryRun refinedRegister (advanceTag tag (label q)) xs) =
        memoryRun AdaptiveThirdPrefixRegister0001.focusedRegister
          (AdaptiveThirdPrefixRegister0001.advanceFocusedTag (projectTag tag) (label q)) xs
      rw [ih, next_projection]

theorem completed_absorbs (tag : Fin 398) (h : 381 ≤ tag.val)
    (hp : tag.val ≠ 391) (a : Fin 19) : advanceTag tag a = tag := by
  have h184 : tag.val ≠ 184 := by omega
  have h347 : tag.val ≠ 347 := by omega
  have h180 : tag.val ≠ 180 := by omega
  have h144 : tag.val ≠ 144 := by omega
  have h340 : tag.val ≠ 340 := by omega
  have h267 : tag.val ≠ 267 := by omega
  have h100 : tag.val ≠ 100 := by omega
  have h381 : ¬ tag.val < 381 := by omega
  by_cases hsmall : tag.val < 385
  · have ho :
        AdaptiveThirdPrefixRegister0001.advanceFocusedTag ⟨tag.val, hsmall⟩ a =
          (⟨tag.val, hsmall⟩ : Fin 385) := by
      simp [AdaptiveThirdPrefixRegister0001.advanceFocusedTag, h184, h347, h381]
    apply Fin.ext
    simp [advanceTag, h184, h347, h180, h144, h340, h267, h100, hp, hsmall, ho, embedTag]
  · simp [advanceTag, h184, h347, h180, h144, h340, h267, h100, hp, hsmall]

private theorem completed_memory (tag : Fin 398) (h : 381 ≤ tag.val)
    (hp : tag.val ≠ 391) (xs : List Nat) :
    memoryRun refinedRegister tag xs = tag := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
      change memoryRun refinedRegister (advanceTag tag (label q)) xs = tag
      rw [completed_absorbs tag h hp]
      exact ih

private theorem memory_append (tag : Fin 398) (xs ys : List Nat) :
    memoryRun refinedRegister tag (xs ++ ys) =
      memoryRun refinedRegister (memoryRun refinedRegister tag xs) ys := by
  induction xs generalizing tag with
  | nil => rfl
  | cons q xs ih => exact ih (refinedRegister.next tag (label q))

private theorem after_prefix (p xs : List Nat) (tag : Fin 398)
    (hp : memoryRun refinedRegister ⟨0, by decide⟩ p = tag)
    (h : 381 ≤ tag.val) (h391 : tag.val ≠ 391) :
    memoryRun refinedRegister ⟨0, by decide⟩ (p ++ xs) = tag := by
  rw [memory_append, hp]
  exact completed_memory tag h h391 xs

private theorem separate_prefixes (p q xs ys : List Nat) (a b : Fin 398)
    (ha : memoryRun refinedRegister ⟨0, by decide⟩ p = a)
    (hb : memoryRun refinedRegister ⟨0, by decide⟩ q = b)
    (ha381 : 381 ≤ a.val) (hb381 : 381 ≤ b.val)
    (ha391 : a.val ≠ 391) (hb391 : b.val ≠ 391) (hne : a ≠ b) :
    memoryRun refinedRegister ⟨0, by decide⟩ (p ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ (q ++ ys) := by
  intro he
  have hl := after_prefix p xs a ha ha381 ha391
  have hr := after_prefix q ys b hb hb381 hb391
  apply hne
  exact hl.symm.trans (he.trans hr)

/-- Persistent separation covers all nine recorded alias families, with
arbitrary independent suffixes. Only register transitions are involved. -/
theorem current_alias_family_separated (xs ys : List Nat) :
    (memoryRun refinedRegister ⟨0, by decide⟩ ([17,4,13] ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ ([17,4,11] ++ ys)) ∧
    (memoryRun refinedRegister ⟨0, by decide⟩ ([8,12,14] ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ ([8,12,6] ++ ys)) ∧
    (memoryRun refinedRegister ⟨0, by decide⟩ ([8,8,5] ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ ([8,8,4] ++ ys)) ∧
    (memoryRun refinedRegister ⟨0, by decide⟩ ([6,10,3] ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ ([6,10,5] ++ ys)) ∧
    (memoryRun refinedRegister ⟨0, by decide⟩ ([8,8,4] ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ ([8,8,2] ++ ys)) ∧
    (memoryRun refinedRegister ⟨0, by decide⟩ ([16,16,4,9] ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ ([16,16,4,17] ++ ys)) ∧
    (memoryRun refinedRegister ⟨0, by decide⟩ ([6,10,3] ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ ([6,10,5] ++ ys)) ∧
    (memoryRun refinedRegister ⟨0, by decide⟩ ([13,0,11] ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ ([13,0,7] ++ ys)) ∧
    (memoryRun refinedRegister ⟨0, by decide⟩ ([4,4,7] ++ xs) ≠
      memoryRun refinedRegister ⟨0, by decide⟩ ([4,4,13] ++ ys)) := by
  exact ⟨separate_prefixes [17,4,13] [17,4,11] xs ys ⟨385, by decide⟩ ⟨383, by decide⟩
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide),
    separate_prefixes [8,12,14] [8,12,6] xs ys ⟨386, by decide⟩ ⟨381, by decide⟩
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide),
    separate_prefixes [8,8,5] [8,8,4] xs ys ⟨388, by decide⟩ ⟨387, by decide⟩
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide),
    separate_prefixes [6,10,3] [6,10,5] xs ys ⟨389, by decide⟩ ⟨390, by decide⟩
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide),
    separate_prefixes [8,8,4] [8,8,2] xs ys ⟨387, by decide⟩ ⟨388, by decide⟩
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide),
    separate_prefixes [16,16,4,9] [16,16,4,17] xs ys ⟨393, by decide⟩ ⟨392, by decide⟩
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide),
    separate_prefixes [6,10,3] [6,10,5] xs ys ⟨389, by decide⟩ ⟨390, by decide⟩
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide),
    separate_prefixes [13,0,11] [13,0,7] xs ys ⟨394, by decide⟩ ⟨395, by decide⟩
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide),
    separate_prefixes [4,4,7] [4,4,13] xs ys ⟨396, by decide⟩ ⟨397, by decide⟩
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)⟩

def savedAliases : List (List Nat × List Nat) :=
  [([17,4,13,7,1,12,3,9,11,15,11,18], [17,4,11,15,11,18]),
   ([8,12,14,6,13,8,7,10,10,7,10,9,9,10,3,4], [8,12,6,15,10,9,9,10,3,4]),
   ([8,8,5,8,4,2,10,17,18,0,2,2,2,6,11,6,8,13,10], [8,8,4,16,16,14,13,1,8,6,8,5,17,8,13,2,18,9,2]),
   ([6,10,3,9,2,16,0,9,17,12,10,12,15,5,18,5,16,4,9,3,14,14], [6,10,5,7,15,16,10,4,2,8,17,3,5,6,6,8,10,16,0,9,17,12,10,12,15,5,18,5,16,4,9,3,14,14]),
   ([8,8,4,16,16,14,13,1,8,6,8,5,17,8,13,2,9,11,13,4,12,4,17,16,16,11,1,1,13,7,9,13,15,1], [8,8,2,4,17,7,0,6,14,12,11,9,14,9,5,1,13,7,9,13,15,1]),
   ([16,16,4,9,14,15,0,13,9,6,4,0,9,9,11,3,6,16,9,7,11,3], [16,16,4,17,1,7,18,0,11,3,6,16,9,7,11,3]),
   ([6,10,3,0,6,3,8,1,15,14,18,14,16,10,6,16,18,12], [6,10,5,8,6,13,8,8,13,5,10,11,8,8,8,10,18,6,16,10,6,16,18,12]),
   ([13,0,11,16,13,6,17,17,6,12,1,3,17,16,17,1,17,14,13,1,14,13,18,6], [13,0,7,5,12,6,11,10,12,0,9,3,17,16,17,1,17,14,13,1,14,13,18,6]),
   ([4,4,7,12,8,9,8,3,4,3,9,12,11,15,15,9,9,13,9,5,6,9,13,15], [4,4,13,9,5,15])]

theorem saved_aliases_separated :
    savedAliases.all (fun p => decide
      (memoryRun refinedRegister ⟨0, by decide⟩ p.1 ≠
       memoryRun refinedRegister ⟨0, by decide⟩ p.2)) = true := by
  decide +kernel

theorem joint_state_capacity_bounds :
    31356317480 * 398 * 3 * 32 = 1198062178275840 ∧
    1198062178275840 < 9007199254740992 ∧
    9007199254740992 < 1198062178275840 * 11 := by
  decide +kernel

#print axioms next_projection
#print axioms memory_projection
#print axioms current_alias_family_separated
#print axioms saved_aliases_separated
#print axioms joint_state_capacity_bounds
end Agent104.DFASafety.NativeRefinements.NineAliasPrefixRefinement0001
