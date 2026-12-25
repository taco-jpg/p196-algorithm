import P196.N228RootPrefix17415.Engine

/-! Positive membership in the relaxed prefix computation.
These theorems do not construct an actual First228 word sequence. -/
namespace N228RootPrefix1741518Positive
open N228RootPrefix17415
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

-- The two private preservation proofs are copied byte-for-byte from checked
-- Engine233cad23. Engine and LayerSplit expose no public forward membership API.
private theorem eraseDups_loop_preserves_mem
    {α : Type} [BEq α] [LawfulBEq α] (x : α) (as : List α) :
    ∀ bs : List α, x ∈ as ∨ x ∈ bs → x ∈ List.eraseDups.loop as bs := by
  induction as with
  | nil =>
      intro bs h
      have hb : x ∈ bs := by simpa only [List.not_mem_nil, false_or] using h
      simpa only [List.eraseDups.loop, List.mem_reverse] using hb
  | cons a as ih =>
      intro bs h
      cases e : bs.elem a with
      | false =>
          rw [List.eraseDups.loop, e]
          apply ih
          rcases h with h | h
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr (List.mem_cons.mpr (Or.inl h))
            · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem a h)
      | true =>
          rw [List.eraseDups.loop, e]
          apply ih
          rcases h with h | h
          · rcases List.mem_cons.mp h with h | h
            · subst x
              exact Or.inr (List.elem_iff.mp e)
            · exact Or.inl h
          · exact Or.inr h

private theorem eraseDups_preserves_mem
    {α : Type} [BEq α] [LawfulBEq α] {x : α} {as : List α}
    (h : x ∈ as) : x ∈ as.eraseDups := by
  exact eraseDups_loop_preserves_mem x as [] (Or.inl h)

/-- One retained candidate is a member of the deduplicated next family. -/
theorem advance_mem_of_candidates
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (S : List (List Nat)) (P U : List Nat)
    (hP : P ∈ S) (hU : U ∈ candidates f P) :
    U ∈ advance f S := by
  change U ∈ (S.flatMap (candidates f)).eraseDups
  exact eraseDups_preserves_mem (List.mem_flatMap.mpr ⟨P,hP,hU⟩)

/-- A saved candidate edge extends membership at the same phase. -/
theorem layers_mem_succ
    {S : List (List Nat)} {n : Nat} {P U : List Nat}
    (hP : P ∈ layers S n)
    (hU : U ∈ candidates (tableFrame n) P) :
    U ∈ layers S (n+1) := by
  change U ∈ advance (tableFrame n) (layers S n)
  exact advance_mem_of_candidates (tableFrame n) (layers S n) P U hP hU

/-- A concrete relaxed member rules out only emptiness of that relaxed layer. -/
theorem layers_ne_nil_of_mem
    {S : List (List Nat)} {n : Nat} {U : List Nat}
    (hU : U ∈ layers S n) : layers S n ≠ [] := by
  intro hnil
  rw [hnil] at hU
  exact List.not_mem_nil hU

#print axioms advance_mem_of_candidates
#print axioms layers_mem_succ
#print axioms layers_ne_nil_of_mem
end N228RootPrefix1741518Positive
