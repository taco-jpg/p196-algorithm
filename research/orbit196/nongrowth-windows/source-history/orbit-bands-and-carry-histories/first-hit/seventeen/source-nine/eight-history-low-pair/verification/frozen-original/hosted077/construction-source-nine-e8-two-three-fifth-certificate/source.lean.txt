import P196.Agent104P620Witness.PrefixInverse

/-!
A new two-level seven-column predecessor certificate for the E8 head18
subfamily with second2, third3, and fifth17. Six original roots have four
complete predecessor occurrences, all in four terminal rows. Both incoming
modes are included by prefixPredecessors. Every row breaks width-seven
reflection. All literal identities remain pending kernel verification.
The list assembly framework is attributed to source f1fe7304; its previous
87-row table is neither copied nor evaluated here.
-/
namespace Actual196SourceNineE8TwoThreeFifthCertificate

open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BreaksSevenReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 6 0 ∨ p.getD 1 0 ≠ p.getD 5 0 ∨
    p.getD 2 0 ≠ p.getD 4 0

def level0 : List (List Nat) := [[18,2,3,8,17,0,9],[18,2,3,8,17,0,18],[18,2,3,8,17,9,18],[18,2,3,17,17,0,9],[18,2,3,17,17,0,18],[18,2,3,17,17,9,18]]

def level1 : List (List Nat) := [[9,1,1,14,8,0,4],[9,1,1,14,8,0,9],[9,1,1,18,18,4,9],[9,1,1,18,18,9,8]]

private theorem row000 :
    prefixPredecessors [18,2,3,8,17,0,9] = [[9,1,1,14,8,0,4]] := by
  decide +kernel

private theorem row001 :
    prefixPredecessors [18,2,3,8,17,0,18] = [[9,1,1,14,8,0,9]] := by
  decide +kernel

private theorem row002 :
    prefixPredecessors [18,2,3,8,17,9,18] = [] := by
  decide +kernel

private theorem row003 :
    prefixPredecessors [18,2,3,17,17,0,9] = [] := by
  decide +kernel

private theorem row004 :
    prefixPredecessors [18,2,3,17,17,0,18] = [] := by
  decide +kernel

private theorem row005 :
    prefixPredecessors [18,2,3,17,17,9,18] = [[9,1,1,18,18,4,9],[9,1,1,18,18,9,8]] := by
  decide +kernel

private theorem row006 :
    prefixPredecessors [9,1,1,14,8,0,4] = [] := by
  decide +kernel

private theorem row007 :
    prefixPredecessors [9,1,1,14,8,0,9] = [] := by
  decide +kernel

private theorem row008 :
    prefixPredecessors [9,1,1,18,18,4,9] = [] := by
  decide +kernel

private theorem row009 :
    prefixPredecessors [9,1,1,18,18,9,8] = [] := by
  decide +kernel

private theorem level0_closed :
    ∀ p : List Nat, p ∈ level0 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level1 := by
  intro p hp s hs
  simp only [level0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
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
    simp only [List.not_mem_nil] at hs
  · rw [row005] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel

private theorem level1_empty :
    ∀ p : List Nat, p ∈ level1 → prefixPredecessors p = [] := by
  intro p hp
  simp only [level1,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact row006
  · exact row007
  · exact row008
  · exact row009

private theorem level0_nonreflection :
    ∀ p : List Nat, p ∈ level0 → BreaksSevenReflection p := by
  intro p hp
  simp only [level0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold BreaksSevenReflection <;> decide +kernel

private theorem level1_nonreflection :
    ∀ p : List Nat, p ∈ level1 → BreaksSevenReflection p := by
  intro p hp
  simp only [level1,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> unfold BreaksSevenReflection <;> decide +kernel

theorem e8_two_three_high_fifth_certificate :
    (∀ p : List Nat, p ∈ level0 →
      ∀ s : List Nat, s ∈ prefixPredecessors p → s ∈ level1) ∧
    (∀ p : List Nat, p ∈ level1 → prefixPredecessors p = []) ∧
    (∀ p : List Nat, p ∈ level0 → BreaksSevenReflection p) ∧
    (∀ p : List Nat, p ∈ level1 → BreaksSevenReflection p) := by
  exact ⟨level0_closed,level1_empty,level0_nonreflection,level1_nonreflection⟩

#print axioms e8_two_three_high_fifth_certificate

end Actual196SourceNineE8TwoThreeFifthCertificate
