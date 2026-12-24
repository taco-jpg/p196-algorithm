import P196.N228RootPrefix17415.Engine

namespace N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

-- Forward membership is copied from the successfully compiled Engine.
-- The operation remains the existing eraseDups.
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


private theorem eraseDups_loop_reflects_mem
    {α : Type} [BEq α] (x : α) (as : List α) :
    ∀ bs : List α, x ∈ List.eraseDups.loop as bs → x ∈ as ∨ x ∈ bs := by
  induction as with
  | nil =>
      intro bs h
      have hb : x ∈ bs := by
        simpa only [List.eraseDups.loop, List.mem_reverse] using h
      exact Or.inr hb
  | cons a as ih =>
      intro bs h
      cases e : bs.elem a with
      | false =>
          rw [List.eraseDups.loop, e] at h
          rcases ih (a :: bs) h with ht | hb
          · exact Or.inl (List.mem_cons_of_mem a ht)
          · rcases List.mem_cons.mp hb with hxa | hb
            · exact Or.inl (List.mem_cons.mpr (Or.inl hxa))
            · exact Or.inr hb
      | true =>
          rw [List.eraseDups.loop, e] at h
          rcases ih bs h with ht | hb
          · exact Or.inl (List.mem_cons_of_mem a ht)
          · exact Or.inr hb

private theorem eraseDups_reflects_mem
    {α : Type} [BEq α] {x : α} {as : List α}
    (h : x ∈ as.eraseDups) : x ∈ as := by
  rcases eraseDups_loop_reflects_mem x as [] h with ha | hn
  · exact ha
  · exact False.elim (List.not_mem_nil hn)

private theorem mem_advance_iff
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (S : List (List Nat)) (U : List Nat) :
    U ∈ advance f S ↔ ∃ P, P ∈ S ∧ U ∈ candidates f P := by
  constructor
  · intro h
    change U ∈ (S.flatMap (candidates f)).eraseDups at h
    exact List.mem_flatMap.mp (eraseDups_reflects_mem h)
  · intro h
    change U ∈ (S.flatMap (candidates f)).eraseDups
    exact eraseDups_preserves_mem (List.mem_flatMap.mpr h)

private theorem layers_mem_singleton
    (n : Nat) (S : List (List Nat)) (U : List Nat)
    (h : U ∈ layers S n) :
    ∃ P, P ∈ S ∧ U ∈ layers [P] n := by
  induction n generalizing U with
  | zero =>
      refine ⟨U,h,?_⟩
      change U ∈ [U]
      exact List.mem_cons.mpr (Or.inl rfl)
  | succ n ih =>
      have ha : U ∈ advance (tableFrame n) (layers S n) := h
      obtain ⟨V,hV,hUV⟩ := (mem_advance_iff (tableFrame n) (layers S n) U).mp ha
      obtain ⟨P,hP,hVP⟩ := ih V hV
      refine ⟨P,hP,?_⟩
      change U ∈ advance (tableFrame n) (layers [P] n)
      exact (mem_advance_iff (tableFrame n) (layers [P] n) U).mpr ⟨V,hVP,hUV⟩

/-- Combine separate empty computations without evaluating the union. -/
theorem layers_eq_nil_of_singletons
    (S : List (List Nat)) (n : Nat)
    (h : ∀ P, P ∈ S → layers [P] n = []) :
    layers S n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro U hU
  obtain ⟨P,hP,hUP⟩ := layers_mem_singleton n S U hU
  rw [h P hP] at hUP
  exact List.not_mem_nil hUP

#print axioms layers_eq_nil_of_singletons
end N228RootPrefix17415
