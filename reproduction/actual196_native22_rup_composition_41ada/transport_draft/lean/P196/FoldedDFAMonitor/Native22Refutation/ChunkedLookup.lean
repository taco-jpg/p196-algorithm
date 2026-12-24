import Init.Data.List.Lemmas

universe u
namespace Agent104.DFASafety.Native22Refutation.LookupRepair

def chunkedLookup {α : Type u} : List (Nat × List α) → Nat → Option α
  | [], _ => none
  | (width, values) :: rest, i =>
      if i < width then values[i]? else chunkedLookup rest (i - width)

theorem chunkedLookup_eq_flatMap {α : Type u} (chunks : List (Nat × List α)) (i : Nat) :
    (∀ c ∈ chunks, c.1 = c.2.length) →
    chunkedLookup chunks i = (chunks.flatMap Prod.snd)[i]? := by
  induction chunks generalizing i with
  | nil => intro _; rfl
  | cons part rest ih =>
    intro h
    rcases part with ⟨width, values⟩
    have hw : width = values.length := h (width, values) (by simp)
    have ht : ∀ c ∈ rest, c.1 = c.2.length := by
      intro c hc
      exact h c (by simp [hc])
    simp only [chunkedLookup, List.flatMap_cons]
    rw [List.getElem?_append, ← hw]
    by_cases hi : i < width
    · simp only [if_pos hi]
    · simp only [if_neg hi]
      exact ih (i - width) ht

theorem flatMap_length_eq_widths {α : Type u} (chunks : List (Nat × List α))
    (h : ∀ c ∈ chunks, c.1 = c.2.length) :
    (chunks.flatMap Prod.snd).length = (chunks.map Prod.fst).sum := by
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro c hc
  exact (h c hc).symm

theorem chunkedLookup_getD_mem {α : Type u} (chunks : List (Nat × List α))
    (h : ∀ c ∈ chunks, c.1 = c.2.length) (d : α) (i : Nat)
    (hi : i < (chunks.map Prod.fst).sum) :
    (chunkedLookup chunks i).getD d ∈ chunks.flatMap Prod.snd := by
  have hil : i < (chunks.flatMap Prod.snd).length := by
    rw [flatMap_length_eq_widths chunks h]
    exact hi
  rw [chunkedLookup_eq_flatMap chunks i h, List.getElem?_eq_getElem hil]
  exact List.getElem_mem hil

#print axioms chunkedLookup_eq_flatMap
#print axioms flatMap_length_eq_widths
#print axioms chunkedLookup_getD_mem

end Agent104.DFASafety.Native22Refutation.LookupRepair
