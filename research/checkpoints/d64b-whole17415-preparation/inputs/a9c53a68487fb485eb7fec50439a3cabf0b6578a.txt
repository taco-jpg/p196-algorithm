import P196.N228RootPrefix174.Thirds
import P196.N228RootPrefix17413.Basic
import P196.N228RootPrefix17414.Basic

namespace N228RootPrefix174
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The whole13 and whole14 exclusions leave15 or16 after17,4.
This does not assert that either surviving third is attainable. -/
theorem first228_third_fifteen_or_sixteen (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (z : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,z]++T) : z=15 ∨ z=16 := by
  have hz := first228_third_mem Q h k z T hroot
  simp only [remainingClosedThirds,List.mem_cons,List.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | hnil
  · exact False.elim (N228RootPrefix17413.first228_no_prefix17413 Q h k T hroot)
  · exact False.elim (N228RootPrefix17414.first228_no_prefix17414 Q h k T hroot)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (List.not_mem_nil hnil)

theorem first228_prefix174_fifteen_or_sixteen_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::4::T) :
    ∃ z U, T=z::U ∧ (z=15 ∨ z=16) := by
  obtain ⟨z,U,hT,_⟩ := first228_prefix174_third_shape Q h k T hroot
  refine ⟨z,U,hT,?_⟩
  exact first228_third_fifteen_or_sixteen Q h k z U
    (by simpa only [hT] using hroot)

#print axioms first228_third_fifteen_or_sixteen
#print axioms first228_prefix174_fifteen_or_sixteen_shape
end N228RootPrefix174
