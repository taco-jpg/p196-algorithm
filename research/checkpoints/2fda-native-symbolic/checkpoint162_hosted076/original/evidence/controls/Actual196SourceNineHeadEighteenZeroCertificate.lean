import P196.Agent104P620Witness.PrefixInverse

/-!
Complete finite predecessor data for the fourth-zero arm of the SAME
head-eighteen source. The 43 rows have 42 predecessor occurrences and at
most four edges before an empty predecessor list. Every complete six-column
word fails width-six reflection. All data are untrusted until the ordinary
kernel decisions below pass. No actual orbit witness is assumed by this file.
-/
namespace Actual196SourceNineHeadEighteenZeroCertificate

open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BreaksSixReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 5 0 ∨ p.getD 1 0 ≠ p.getD 4 0 ∨
    p.getD 2 0 ≠ p.getD 3 0

def level0 : List (List Nat) := [[18,2,12,9,6,1],[18,2,12,9,6,2],[18,2,12,9,6,9],[18,2,12,9,6,10],[18,2,12,9,6,11],[18,11,12,9,6,1],[18,11,12,9,6,2],[18,11,12,9,6,9],[18,11,12,9,6,10],[18,11,12,9,6,11]]

def level1 : List (List Nat) := [[9,1,6,4,13,0],[9,1,6,4,13,4],[9,1,6,4,13,9],[9,1,6,4,13,5],[9,5,16,4,3,0],[9,5,16,9,2,10],[9,5,16,4,3,1],[9,5,16,9,2,11],[9,5,16,4,3,4],[9,5,16,9,2,9],[9,5,16,9,2,14],[9,5,16,4,3,5],[9,5,16,9,2,15]]

def level2 : List (List Nat) := [[4,10,12,11,16,1],[4,10,12,11,16,4],[4,10,12,11,16,9],[4,10,12,11,16,2],[4,12,17,14,0,15],[4,12,17,11,11,0],[4,12,17,11,11,1],[4,12,17,14,0,9],[4,12,17,14,0,14],[4,12,17,14,0,17],[4,12,17,11,11,2]]

def level3 : List (List Nat) := [[2,5,6,5,18,0],[2,5,6,5,18,1],[2,5,6,5,18,4],[2,5,6,5,18,9],[2,6,8,15,15,0]]

def level4 : List (List Nat) := [[1,2,13,2,9,0],[1,2,13,2,9,2],[1,2,13,2,9,4],[1,3,4,7,17,9]]

private theorem row000 :
    prefixPredecessors [18,2,12,9,6,1] = [[9,1,6,4,13,0]] := by
  decide

private theorem row001 :
    prefixPredecessors [18,2,12,9,6,2] = [[9,1,6,4,13,0]] := by
  decide

private theorem row002 :
    prefixPredecessors [18,2,12,9,6,9] = [[9,1,6,4,13,4],[9,1,6,4,13,9]] := by
  decide

private theorem row003 :
    prefixPredecessors [18,2,12,9,6,10] = [[9,1,6,4,13,4]] := by
  decide

private theorem row004 :
    prefixPredecessors [18,2,12,9,6,11] = [[9,1,6,4,13,5]] := by
  decide

private theorem row005 :
    prefixPredecessors [18,11,12,9,6,1] = [[9,5,16,4,3,0],[9,5,16,9,2,10]] := by
  decide

private theorem row006 :
    prefixPredecessors [18,11,12,9,6,2] = [[9,5,16,4,3,1],[9,5,16,9,2,11]] := by
  decide

private theorem row007 :
    prefixPredecessors [18,11,12,9,6,9] = [[9,5,16,4,3,4],[9,5,16,9,2,9],[9,5,16,9,2,14]] := by
  decide

private theorem row008 :
    prefixPredecessors [18,11,12,9,6,10] = [[9,5,16,4,3,5],[9,5,16,9,2,15]] := by
  decide

private theorem row009 :
    prefixPredecessors [18,11,12,9,6,11] = [[9,5,16,4,3,5],[9,5,16,9,2,15]] := by
  decide

private theorem row010 :
    prefixPredecessors [9,1,6,4,13,0] = [] := by
  decide

private theorem row011 :
    prefixPredecessors [9,1,6,4,13,4] = [[4,10,12,11,16,1]] := by
  decide

private theorem row012 :
    prefixPredecessors [9,1,6,4,13,9] = [[4,10,12,11,16,4],[4,10,12,11,16,9]] := by
  decide

private theorem row013 :
    prefixPredecessors [9,1,6,4,13,5] = [[4,10,12,11,16,2]] := by
  decide

private theorem row014 :
    prefixPredecessors [9,5,16,4,3,0] = [] := by
  decide

private theorem row015 :
    prefixPredecessors [9,5,16,9,2,10] = [[4,12,17,14,0,15]] := by
  decide

private theorem row016 :
    prefixPredecessors [9,5,16,4,3,1] = [[4,12,17,11,11,0]] := by
  decide

private theorem row017 :
    prefixPredecessors [9,5,16,9,2,11] = [[4,12,17,14,0,15]] := by
  decide

private theorem row018 :
    prefixPredecessors [9,5,16,4,3,4] = [[4,12,17,11,11,1]] := by
  decide

private theorem row019 :
    prefixPredecessors [9,5,16,9,2,9] = [[4,12,17,14,0,9],[4,12,17,14,0,14]] := by
  decide

private theorem row020 :
    prefixPredecessors [9,5,16,9,2,14] = [[4,12,17,14,0,17]] := by
  decide

private theorem row021 :
    prefixPredecessors [9,5,16,4,3,5] = [[4,12,17,11,11,2]] := by
  decide

private theorem row022 :
    prefixPredecessors [9,5,16,9,2,15] = [[4,12,17,14,0,17]] := by
  decide

private theorem row023 :
    prefixPredecessors [4,10,12,11,16,1] = [[2,5,6,5,18,0]] := by
  decide

private theorem row024 :
    prefixPredecessors [4,10,12,11,16,4] = [[2,5,6,5,18,1]] := by
  decide

private theorem row025 :
    prefixPredecessors [4,10,12,11,16,9] = [[2,5,6,5,18,4],[2,5,6,5,18,9]] := by
  decide

private theorem row026 :
    prefixPredecessors [4,10,12,11,16,2] = [[2,5,6,5,18,0]] := by
  decide

private theorem row027 :
    prefixPredecessors [4,12,17,14,0,15] = [] := by
  decide

private theorem row028 :
    prefixPredecessors [4,12,17,11,11,0] = [] := by
  decide

private theorem row029 :
    prefixPredecessors [4,12,17,11,11,1] = [[2,6,8,15,15,0]] := by
  decide

private theorem row030 :
    prefixPredecessors [4,12,17,14,0,9] = [] := by
  decide

private theorem row031 :
    prefixPredecessors [4,12,17,14,0,14] = [] := by
  decide

private theorem row032 :
    prefixPredecessors [4,12,17,14,0,17] = [] := by
  decide

private theorem row033 :
    prefixPredecessors [4,12,17,11,11,2] = [[2,6,8,15,15,0]] := by
  decide

private theorem row034 :
    prefixPredecessors [2,5,6,5,18,0] = [[1,2,13,2,9,0]] := by
  decide

private theorem row035 :
    prefixPredecessors [2,5,6,5,18,1] = [[1,2,13,2,9,0]] := by
  decide

private theorem row036 :
    prefixPredecessors [2,5,6,5,18,4] = [[1,2,13,2,9,2]] := by
  decide

private theorem row037 :
    prefixPredecessors [2,5,6,5,18,9] = [[1,2,13,2,9,4]] := by
  decide

private theorem row038 :
    prefixPredecessors [2,6,8,15,15,0] = [[1,3,4,7,17,9]] := by
  decide

private theorem row039 :
    prefixPredecessors [1,2,13,2,9,0] = [] := by
  decide

private theorem row040 :
    prefixPredecessors [1,2,13,2,9,2] = [] := by
  decide

private theorem row041 :
    prefixPredecessors [1,2,13,2,9,4] = [] := by
  decide

private theorem row042 :
    prefixPredecessors [1,3,4,7,17,9] = [] := by
  decide

private theorem level0_closed :
    ∀ p : List Nat, p ∈ level0 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level1 := by
  intro p hp s hs
  simp only [level0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [row000] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inl rfl))
  · rw [row001] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inl rfl))
  · rw [row002] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))
  · rw [row003] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
  · rw [row004] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))
  · rw [row005] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))
  · rw [row006] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))
  · rw [row007] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))))
  · rw [row008] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))))))))
  · rw [row009] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))))))))

private theorem level1_closed :
    ∀ p : List Nat, p ∈ level1 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level2 := by
  intro p hp s hs
  simp only [level1,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [row010] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row011] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inl rfl))
  · rw [row012] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))
  · rw [row013] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))
  · rw [row014] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row015] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))
  · rw [row016] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))
  · rw [row017] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))
  · rw [row018] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))
  · rw [row019] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))
  · rw [row020] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))
  · rw [row021] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))))
  · rw [row022] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))))))))))))

private theorem level2_closed :
    ∀ p : List Nat, p ∈ level2 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level3 := by
  intro p hp s hs
  simp only [level2,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [row023] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inl rfl))
  · rw [row024] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
  · rw [row025] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))
    · exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))
  · rw [row026] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inl rfl))
  · rw [row027] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row028] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row029] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))
  · rw [row030] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row031] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row032] at hs
    simp only [List.not_mem_nil] at hs
  · rw [row033] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))

private theorem level3_closed :
    ∀ p : List Nat, p ∈ level3 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level4 := by
  intro p hp s hs
  simp only [level3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [row034] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inl rfl))
  · rw [row035] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inl rfl))
  · rw [row036] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
  · rw [row037] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))
  · rw [row038] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))

private theorem level4_empty :
    ∀ p : List Nat, p ∈ level4 → prefixPredecessors p = [] := by
  intro p hp
  simp only [level4,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact row039
  · exact row040
  · exact row041
  · exact row042

private theorem level0_nonreflection :
    ∀ p : List Nat, p ∈ level0 → BreaksSixReflection p := by
  intro p hp
  simp only [level0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSixReflection <;> decide

private theorem level1_nonreflection :
    ∀ p : List Nat, p ∈ level1 → BreaksSixReflection p := by
  intro p hp
  simp only [level1,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSixReflection <;> decide

private theorem level2_nonreflection :
    ∀ p : List Nat, p ∈ level2 → BreaksSixReflection p := by
  intro p hp
  simp only [level2,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSixReflection <;> decide

private theorem level3_nonreflection :
    ∀ p : List Nat, p ∈ level3 → BreaksSixReflection p := by
  intro p hp
  simp only [level3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSixReflection <;> decide

private theorem level4_nonreflection :
    ∀ p : List Nat, p ∈ level4 → BreaksSixReflection p := by
  intro p hp
  simp only [level4,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> unfold BreaksSixReflection <;> decide

theorem head_eighteen_czero_sixth_certificate :
    (∀ p : List Nat, p ∈ level0 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level1) ∧
    (∀ p : List Nat, p ∈ level1 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level2) ∧
    (∀ p : List Nat, p ∈ level2 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level3) ∧
    (∀ p : List Nat, p ∈ level3 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level4) ∧
    (∀ p : List Nat, p ∈ level4 → prefixPredecessors p = []) ∧
    (∀ p : List Nat, p ∈ level0 → BreaksSixReflection p) ∧
    (∀ p : List Nat, p ∈ level1 → BreaksSixReflection p) ∧
    (∀ p : List Nat, p ∈ level2 → BreaksSixReflection p) ∧
    (∀ p : List Nat, p ∈ level3 → BreaksSixReflection p) ∧
    (∀ p : List Nat, p ∈ level4 → BreaksSixReflection p) := by
  exact ⟨level0_closed,level1_closed,level2_closed,level3_closed,
    level4_empty,level0_nonreflection,level1_nonreflection,
    level2_nonreflection,level3_nonreflection,level4_nonreflection⟩

#print axioms head_eighteen_czero_sixth_certificate

end Actual196SourceNineHeadEighteenZeroCertificate
