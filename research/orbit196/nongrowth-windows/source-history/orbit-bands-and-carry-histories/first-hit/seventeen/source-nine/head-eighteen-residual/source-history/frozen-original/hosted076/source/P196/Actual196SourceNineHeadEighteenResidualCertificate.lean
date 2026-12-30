import P196.Agent104P620Witness.PrefixInverse

/-!
Complete seven-column predecessor certificate for three guarded head18
families retained by the original source-nine history. There are 87 distinct
rows, 77 complete predecessor occurrences, and five levels. Each nonempty
edge advances one level; all final predecessor lists are empty. Every row
breaks width-seven reflection. These literal decisions are untrusted until
kernel verification. The list-assembly design is adapted from the earlier
43-row source4c5955b8, with zero credit for the existing proof framework.
-/
namespace Actual196SourceNineHeadEighteenResidualCertificate

open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BreaksSevenReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 6 0 ∨ p.getD 1 0 ≠ p.getD 5 0 ∨
    p.getD 2 0 ≠ p.getD 4 0

def level0 : List (List Nat) := [[18,11,3,8,8,0,9],[18,11,3,8,8,0,18],[18,11,3,8,17,0,9],[18,11,3,8,17,0,18],[18,11,3,8,17,9,18],[18,11,3,17,8,0,9],[18,11,3,17,8,0,18],[18,11,3,17,17,0,9],[18,11,3,17,17,0,18],[18,11,3,17,17,9,18],[18,11,12,17,9,6,3],[18,11,12,17,9,6,4],[18,11,12,17,9,6,12],[18,11,12,17,9,6,13],[18,11,3,17,9,8,1],[18,11,3,17,9,8,10]]

def level1 : List (List Nat) := [[9,5,11,13,13,9,14],[9,5,11,13,13,9,18],[9,5,11,13,18,4,9],[9,5,11,13,18,9,8],[9,5,11,18,3,10,4],[9,5,11,18,3,10,9],[9,5,11,18,3,10,8],[9,5,11,18,8,0,4],[9,5,11,18,8,0,9],[9,5,16,8,4,13,1],[9,5,16,8,4,13,5],[9,5,16,8,4,13,6],[9,5,11,18,4,4,0],[9,5,11,18,9,3,10],[9,5,11,18,4,4,5],[9,5,11,18,9,3,15]]

def level2 : List (List Nat) := [[4,12,15,6,6,9,17],[4,12,15,6,6,14,16],[4,12,15,6,6,14,18],[4,12,15,6,9,2,4],[4,12,15,6,9,4,14],[4,12,15,8,11,14,11],[4,12,15,8,11,14,14],[4,12,15,8,11,14,13],[4,12,17,13,11,16,0],[4,12,17,13,11,16,2],[4,12,15,8,12,1,10],[4,12,15,8,9,11,14],[4,12,15,8,14,11,4],[4,12,15,8,12,1,12],[4,12,15,8,9,11,17],[4,12,15,8,14,11,7]]

def level3 : List (List Nat) := [[2,6,7,13,2,9,18],[2,6,7,13,2,14,18],[2,6,7,13,2,17,7],[2,6,7,13,2,17,8],[2,6,7,13,4,1,2],[2,6,7,13,9,0,12],[2,6,7,13,4,2,7],[2,6,7,13,9,1,17],[2,6,7,14,5,7,5],[2,6,7,14,5,7,7],[2,6,7,14,5,7,6],[2,6,8,16,15,7,10],[2,6,8,16,15,7,11],[2,6,7,14,5,10,14],[2,6,7,14,4,5,17],[2,6,7,14,9,5,7],[2,6,7,14,6,15,11],[2,6,7,14,5,10,15],[2,6,7,14,4,5,18],[2,6,7,14,9,5,8],[2,6,7,14,6,15,13]]

def level4 : List (List Nat) := [[1,3,3,16,10,14,8],[1,3,3,16,10,16,18],[1,3,3,16,10,18,3],[1,3,3,16,11,10,0],[1,3,3,16,11,10,13],[1,3,3,16,14,0,8],[1,3,3,17,2,3,12],[1,3,3,17,2,3,13],[1,3,4,8,7,13,14],[1,3,4,8,7,13,15],[1,3,3,17,2,5,7],[1,3,3,17,1,12,18],[1,3,3,17,4,2,13],[1,3,3,17,9,2,3],[1,3,3,17,2,17,15],[1,3,3,17,4,2,14],[1,3,3,17,9,2,4],[1,3,3,17,2,17,16]]

private theorem row000 :
    prefixPredecessors [18,11,3,8,8,0,9] = [[9,5,11,13,13,9,14]] := by
  decide +kernel

private theorem row001 :
    prefixPredecessors [18,11,3,8,8,0,18] = [[9,5,11,13,13,9,18]] := by
  decide +kernel

private theorem row002 :
    prefixPredecessors [18,11,3,8,17,0,9] = [] := by
  decide +kernel

private theorem row003 :
    prefixPredecessors [18,11,3,8,17,0,18] = [] := by
  decide +kernel

private theorem row004 :
    prefixPredecessors [18,11,3,8,17,9,18] = [[9,5,11,13,18,4,9],[9,5,11,13,18,9,8]] := by
  decide +kernel

private theorem row005 :
    prefixPredecessors [18,11,3,17,8,0,9] = [[9,5,11,18,3,10,4],[9,5,11,18,3,10,9]] := by
  decide +kernel

private theorem row006 :
    prefixPredecessors [18,11,3,17,8,0,18] = [[9,5,11,18,3,10,8]] := by
  decide +kernel

private theorem row007 :
    prefixPredecessors [18,11,3,17,17,0,9] = [[9,5,11,18,8,0,4]] := by
  decide +kernel

private theorem row008 :
    prefixPredecessors [18,11,3,17,17,0,18] = [[9,5,11,18,8,0,9]] := by
  decide +kernel

private theorem row009 :
    prefixPredecessors [18,11,3,17,17,9,18] = [] := by
  decide +kernel

private theorem row010 :
    prefixPredecessors [18,11,12,17,9,6,3] = [[9,5,16,8,4,13,1]] := by
  decide +kernel

private theorem row011 :
    prefixPredecessors [18,11,12,17,9,6,4] = [[9,5,16,8,4,13,1]] := by
  decide +kernel

private theorem row012 :
    prefixPredecessors [18,11,12,17,9,6,12] = [[9,5,16,8,4,13,5]] := by
  decide +kernel

private theorem row013 :
    prefixPredecessors [18,11,12,17,9,6,13] = [[9,5,16,8,4,13,6]] := by
  decide +kernel

private theorem row014 :
    prefixPredecessors [18,11,3,17,9,8,1] = [[9,5,11,18,4,4,0],[9,5,11,18,9,3,10]] := by
  decide +kernel

private theorem row015 :
    prefixPredecessors [18,11,3,17,9,8,10] = [[9,5,11,18,4,4,5],[9,5,11,18,9,3,15]] := by
  decide +kernel

private theorem row016 :
    prefixPredecessors [9,5,11,13,13,9,14] = [[4,12,15,6,6,9,17],[4,12,15,6,6,14,16]] := by
  decide +kernel

private theorem row017 :
    prefixPredecessors [9,5,11,13,13,9,18] = [[4,12,15,6,6,14,18]] := by
  decide +kernel

private theorem row018 :
    prefixPredecessors [9,5,11,13,18,4,9] = [[4,12,15,6,9,2,4]] := by
  decide +kernel

private theorem row019 :
    prefixPredecessors [9,5,11,13,18,9,8] = [[4,12,15,6,9,4,14]] := by
  decide +kernel

private theorem row020 :
    prefixPredecessors [9,5,11,18,3,10,4] = [[4,12,15,8,11,14,11]] := by
  decide +kernel

private theorem row021 :
    prefixPredecessors [9,5,11,18,3,10,9] = [[4,12,15,8,11,14,14]] := by
  decide +kernel

private theorem row022 :
    prefixPredecessors [9,5,11,18,3,10,8] = [[4,12,15,8,11,14,13]] := by
  decide +kernel

private theorem row023 :
    prefixPredecessors [9,5,11,18,8,0,4] = [] := by
  decide +kernel

private theorem row024 :
    prefixPredecessors [9,5,11,18,8,0,9] = [] := by
  decide +kernel

private theorem row025 :
    prefixPredecessors [9,5,16,8,4,13,1] = [[4,12,17,13,11,16,0]] := by
  decide +kernel

private theorem row026 :
    prefixPredecessors [9,5,16,8,4,13,5] = [[4,12,17,13,11,16,2]] := by
  decide +kernel

private theorem row027 :
    prefixPredecessors [9,5,16,8,4,13,6] = [[4,12,17,13,11,16,2]] := by
  decide +kernel

private theorem row028 :
    prefixPredecessors [9,5,11,18,4,4,0] = [[4,12,15,8,12,1,10]] := by
  decide +kernel

private theorem row029 :
    prefixPredecessors [9,5,11,18,9,3,10] = [[4,12,15,8,9,11,14],[4,12,15,8,14,11,4]] := by
  decide +kernel

private theorem row030 :
    prefixPredecessors [9,5,11,18,4,4,5] = [[4,12,15,8,12,1,12]] := by
  decide +kernel

private theorem row031 :
    prefixPredecessors [9,5,11,18,9,3,15] = [[4,12,15,8,9,11,17],[4,12,15,8,14,11,7]] := by
  decide +kernel

private theorem row032 :
    prefixPredecessors [4,12,15,6,6,9,17] = [[2,6,7,13,2,9,18],[2,6,7,13,2,14,18]] := by
  decide +kernel

private theorem row033 :
    prefixPredecessors [4,12,15,6,6,14,16] = [[2,6,7,13,2,17,7]] := by
  decide +kernel

private theorem row034 :
    prefixPredecessors [4,12,15,6,6,14,18] = [[2,6,7,13,2,17,8]] := by
  decide +kernel

private theorem row035 :
    prefixPredecessors [4,12,15,6,9,2,4] = [[2,6,7,13,4,1,2],[2,6,7,13,9,0,12]] := by
  decide +kernel

private theorem row036 :
    prefixPredecessors [4,12,15,6,9,4,14] = [[2,6,7,13,4,2,7],[2,6,7,13,9,1,17]] := by
  decide +kernel

private theorem row037 :
    prefixPredecessors [4,12,15,8,11,14,11] = [[2,6,7,14,5,7,5]] := by
  decide +kernel

private theorem row038 :
    prefixPredecessors [4,12,15,8,11,14,14] = [[2,6,7,14,5,7,7]] := by
  decide +kernel

private theorem row039 :
    prefixPredecessors [4,12,15,8,11,14,13] = [[2,6,7,14,5,7,6]] := by
  decide +kernel

private theorem row040 :
    prefixPredecessors [4,12,17,13,11,16,0] = [[2,6,8,16,15,7,10]] := by
  decide +kernel

private theorem row041 :
    prefixPredecessors [4,12,17,13,11,16,2] = [[2,6,8,16,15,7,11]] := by
  decide +kernel

private theorem row042 :
    prefixPredecessors [4,12,15,8,12,1,10] = [[2,6,7,14,5,10,14]] := by
  decide +kernel

private theorem row043 :
    prefixPredecessors [4,12,15,8,9,11,14] = [[2,6,7,14,4,5,17],[2,6,7,14,9,5,7]] := by
  decide +kernel

private theorem row044 :
    prefixPredecessors [4,12,15,8,14,11,4] = [[2,6,7,14,6,15,11]] := by
  decide +kernel

private theorem row045 :
    prefixPredecessors [4,12,15,8,12,1,12] = [[2,6,7,14,5,10,15]] := by
  decide +kernel

private theorem row046 :
    prefixPredecessors [4,12,15,8,9,11,17] = [[2,6,7,14,4,5,18],[2,6,7,14,9,5,8]] := by
  decide +kernel

private theorem row047 :
    prefixPredecessors [4,12,15,8,14,11,7] = [[2,6,7,14,6,15,13]] := by
  decide +kernel

private theorem row048 :
    prefixPredecessors [2,6,7,13,2,9,18] = [[1,3,3,16,10,14,8]] := by
  decide +kernel

private theorem row049 :
    prefixPredecessors [2,6,7,13,2,14,18] = [[1,3,3,16,10,16,18]] := by
  decide +kernel

private theorem row050 :
    prefixPredecessors [2,6,7,13,2,17,7] = [[1,3,3,16,10,18,3]] := by
  decide +kernel

private theorem row051 :
    prefixPredecessors [2,6,7,13,2,17,8] = [[1,3,3,16,10,18,3]] := by
  decide +kernel

private theorem row052 :
    prefixPredecessors [2,6,7,13,4,1,2] = [[1,3,3,16,11,10,0]] := by
  decide +kernel

private theorem row053 :
    prefixPredecessors [2,6,7,13,9,0,12] = [] := by
  decide +kernel

private theorem row054 :
    prefixPredecessors [2,6,7,13,4,2,7] = [[1,3,3,16,11,10,13]] := by
  decide +kernel

private theorem row055 :
    prefixPredecessors [2,6,7,13,9,1,17] = [[1,3,3,16,14,0,8]] := by
  decide +kernel

private theorem row056 :
    prefixPredecessors [2,6,7,14,5,7,5] = [[1,3,3,17,2,3,12]] := by
  decide +kernel

private theorem row057 :
    prefixPredecessors [2,6,7,14,5,7,7] = [[1,3,3,17,2,3,13]] := by
  decide +kernel

private theorem row058 :
    prefixPredecessors [2,6,7,14,5,7,6] = [[1,3,3,17,2,3,13]] := by
  decide +kernel

private theorem row059 :
    prefixPredecessors [2,6,8,16,15,7,10] = [[1,3,4,8,7,13,14]] := by
  decide +kernel

private theorem row060 :
    prefixPredecessors [2,6,8,16,15,7,11] = [[1,3,4,8,7,13,15]] := by
  decide +kernel

private theorem row061 :
    prefixPredecessors [2,6,7,14,5,10,14] = [[1,3,3,17,2,5,7]] := by
  decide +kernel

private theorem row062 :
    prefixPredecessors [2,6,7,14,4,5,17] = [[1,3,3,17,1,12,18]] := by
  decide +kernel

private theorem row063 :
    prefixPredecessors [2,6,7,14,9,5,7] = [[1,3,3,17,4,2,13],[1,3,3,17,9,2,3]] := by
  decide +kernel

private theorem row064 :
    prefixPredecessors [2,6,7,14,6,15,11] = [[1,3,3,17,2,17,15]] := by
  decide +kernel

private theorem row065 :
    prefixPredecessors [2,6,7,14,5,10,15] = [[1,3,3,17,2,5,7]] := by
  decide +kernel

private theorem row066 :
    prefixPredecessors [2,6,7,14,4,5,18] = [[1,3,3,17,1,12,18]] := by
  decide +kernel

private theorem row067 :
    prefixPredecessors [2,6,7,14,9,5,8] = [[1,3,3,17,4,2,14],[1,3,3,17,9,2,4]] := by
  decide +kernel

private theorem row068 :
    prefixPredecessors [2,6,7,14,6,15,13] = [[1,3,3,17,2,17,16]] := by
  decide +kernel

private theorem row069 :
    prefixPredecessors [1,3,3,16,10,14,8] = [] := by
  decide +kernel

private theorem row070 :
    prefixPredecessors [1,3,3,16,10,16,18] = [] := by
  decide +kernel

private theorem row071 :
    prefixPredecessors [1,3,3,16,10,18,3] = [] := by
  decide +kernel

private theorem row072 :
    prefixPredecessors [1,3,3,16,11,10,0] = [] := by
  decide +kernel

private theorem row073 :
    prefixPredecessors [1,3,3,16,11,10,13] = [] := by
  decide +kernel

private theorem row074 :
    prefixPredecessors [1,3,3,16,14,0,8] = [] := by
  decide +kernel

private theorem row075 :
    prefixPredecessors [1,3,3,17,2,3,12] = [] := by
  decide +kernel

private theorem row076 :
    prefixPredecessors [1,3,3,17,2,3,13] = [] := by
  decide +kernel

private theorem row077 :
    prefixPredecessors [1,3,4,8,7,13,14] = [] := by
  decide +kernel

private theorem row078 :
    prefixPredecessors [1,3,4,8,7,13,15] = [] := by
  decide +kernel

private theorem row079 :
    prefixPredecessors [1,3,3,17,2,5,7] = [] := by
  decide +kernel

private theorem row080 :
    prefixPredecessors [1,3,3,17,1,12,18] = [] := by
  decide +kernel

private theorem row081 :
    prefixPredecessors [1,3,3,17,4,2,13] = [] := by
  decide +kernel

private theorem row082 :
    prefixPredecessors [1,3,3,17,9,2,3] = [] := by
  decide +kernel

private theorem row083 :
    prefixPredecessors [1,3,3,17,2,17,15] = [] := by
  decide +kernel

private theorem row084 :
    prefixPredecessors [1,3,3,17,4,2,14] = [] := by
  decide +kernel

private theorem row085 :
    prefixPredecessors [1,3,3,17,9,2,4] = [] := by
  decide +kernel

private theorem row086 :
    prefixPredecessors [1,3,3,17,2,17,16] = [] := by
  decide +kernel

private theorem level0_closed :
    ∀ p : List Nat, p ∈ level0 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level1 := by
  intro p hp s hs
  simp only [level0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [row000] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row001] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row002] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row003] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row004] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row005] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row006] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row007] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row008] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row009] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row010] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row011] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row012] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row013] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row014] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row015] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel

private theorem level1_closed :
    ∀ p : List Nat, p ∈ level1 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level2 := by
  intro p hp s hs
  simp only [level1,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [row016] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row017] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row018] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row019] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row020] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row021] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row022] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row023] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row024] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row025] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row026] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row027] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row028] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row029] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row030] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row031] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel

private theorem level2_closed :
    ∀ p : List Nat, p ∈ level2 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level3 := by
  intro p hp s hs
  simp only [level2,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [row032] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row033] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row034] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row035] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row036] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row037] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row038] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row039] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row040] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row041] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row042] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row043] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row044] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row045] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row046] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row047] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel

private theorem level3_closed :
    ∀ p : List Nat, p ∈ level3 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level4 := by
  intro p hp s hs
  simp only [level3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [row048] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row049] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row050] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row051] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row052] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row053] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row054] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row055] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row056] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row057] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row058] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row059] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row060] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row061] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row062] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row063] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row064] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row065] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row066] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel
  · rw [row067] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel
  · rw [row068] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    decide +kernel

private theorem level4_empty :
    ∀ p : List Nat, p ∈ level4 → prefixPredecessors p = [] := by
  intro p hp
  simp only [level4,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row069
  · exact row070
  · exact row071
  · exact row072
  · exact row073
  · exact row074
  · exact row075
  · exact row076
  · exact row077
  · exact row078
  · exact row079
  · exact row080
  · exact row081
  · exact row082
  · exact row083
  · exact row084
  · exact row085
  · exact row086

private theorem level0_nonreflection :
    ∀ p : List Nat, p ∈ level0 → BreaksSevenReflection p := by
  intro p hp
  simp only [level0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSevenReflection <;> decide +kernel

private theorem level1_nonreflection :
    ∀ p : List Nat, p ∈ level1 → BreaksSevenReflection p := by
  intro p hp
  simp only [level1,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSevenReflection <;> decide +kernel

private theorem level2_nonreflection :
    ∀ p : List Nat, p ∈ level2 → BreaksSevenReflection p := by
  intro p hp
  simp only [level2,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSevenReflection <;> decide +kernel

private theorem level3_nonreflection :
    ∀ p : List Nat, p ∈ level3 → BreaksSevenReflection p := by
  intro p hp
  simp only [level3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSevenReflection <;> decide +kernel

private theorem level4_nonreflection :
    ∀ p : List Nat, p ∈ level4 → BreaksSevenReflection p := by
  intro p hp
  simp only [level4,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSevenReflection <;> decide +kernel

theorem head_eighteen_residual_seventh_certificate :
    (∀ p : List Nat, p ∈ level0 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level1) ∧
    (∀ p : List Nat, p ∈ level1 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level2) ∧
    (∀ p : List Nat, p ∈ level2 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level3) ∧
    (∀ p : List Nat, p ∈ level3 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level4) ∧
    (∀ p : List Nat, p ∈ level4 → prefixPredecessors p = []) ∧
    (∀ p : List Nat, p ∈ level0 → BreaksSevenReflection p) ∧
    (∀ p : List Nat, p ∈ level1 → BreaksSevenReflection p) ∧
    (∀ p : List Nat, p ∈ level2 → BreaksSevenReflection p) ∧
    (∀ p : List Nat, p ∈ level3 → BreaksSevenReflection p) ∧
    (∀ p : List Nat, p ∈ level4 → BreaksSevenReflection p) := by
  exact ⟨level0_closed,level1_closed,level2_closed,level3_closed,
    level4_empty,level0_nonreflection,level1_nonreflection,
    level2_nonreflection,level3_nonreflection,level4_nonreflection⟩

#print axioms head_eighteen_residual_seventh_certificate

end Actual196SourceNineHeadEighteenResidualCertificate
