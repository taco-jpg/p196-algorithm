import P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct

/-!
SOURCE_ONLY_UNCOMPILED.
Completeness of the literal finite one-column choice list and its
vertical product. This reuses the original Transition and emit, rather
than replacing them by a scalar classification.
-/
namespace Direct196Overflow.AZeroProductChoiceCompleteness
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFoldedPredecessorExperiment
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
set_option autoImplicit false
set_option Elab.async false

def ProductColumn : List State → List Nat → List State → Nat → Prop
  | [],[],[],_ => True
  | s::ss,x::xs,t::ts,y =>
      Transition s x t ∧ emit s x t.high=y ∧ ProductColumn ss xs ts x
  | _,_,_,_ => False

/-- Every actual local transition with the prescribed output occurs in
the existing finite list, including all its original state fields. -/
theorem stepChoices_complete
    (s t : State) (x y : Nat)
    (ht : Transition s x t) (he : emit s x t.high=y) :
    (x,t) ∈ stepChoices s y := by
  unfold stepChoices
  apply List.mem_flatMap.mpr
  refine ⟨x,?_,?_⟩
  · have bound := ht.1
    have below : x<19 := by omega
    simpa using below
  · apply List.mem_filterMap.mpr
    refine ⟨t.high,?_,?_⟩
    · have bound := ht.2.2.1
      have below : t.high<2 := by omega
      simpa using below
    · have same : t=nextState s x t.high := ht.2.2.2.2
      have condition : Transition s x t ∧ emit s x t.high=y := ⟨ht,he⟩
      simp only [←same,if_pos condition]

/-- Preserve the entire vertical column, not only its output digit. -/
theorem productStep_complete
    (ss ts : List State) (xs : List Nat) (y : Nat)
    (h : ProductColumn ss xs ts y) :
    (xs,ts) ∈ productStep ss y := by
  induction ss generalizing xs ts y with
  | nil =>
      cases xs <;> cases ts <;> simp_all [ProductColumn,productStep]
  | cons s rest ih =>
      cases xs with
      | nil => simp [ProductColumn] at h
      | cons x tail =>
          cases ts with
          | nil => simp [ProductColumn] at h
          | cons t next =>
              obtain ⟨ht,he,hr⟩ := h
              have localChoice := stepChoices_complete s t x y ht he
              have wholeTail := ih (xs := tail) (ts := next) (y := x) hr
              apply List.mem_flatMap.mpr
              refine ⟨(x,t),localChoice,?_⟩
              exact List.mem_map.mpr ⟨(tail,next),wholeTail,rfl⟩

#print axioms stepChoices_complete
#print axioms productStep_complete
end Direct196Overflow.AZeroProductChoiceCompleteness
