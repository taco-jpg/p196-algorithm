import P196.N228RootPrefix174.FifteenOrSixteen
import P196.N228RootPrefix17415.FifteenExclusion

namespace N228RootPrefix174
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Excluding the entire third15 branch forces the same physical third16.
No attaining root or closed First228 witness is asserted. -/
theorem first228_third_sixteen (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (z : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,z]++T) : z=16 := by
  rcases first228_third_fifteen_or_sixteen Q h k z T hroot with h15 | h16
  · subst z
    exact False.elim (N228RootPrefix17415.first228_no_prefix17415 Q h k T hroot)
  · exact h16

/-- The existing physical nonempty-tail cover is preserved; even a root
initially stated with an arbitrary finite tail must contain the third16. -/
theorem first228_prefix174_sixteen_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::4::T) : ∃ U, T=16::U := by
  obtain ⟨z,U,hT,_⟩ := first228_prefix174_fifteen_or_sixteen_shape Q h k T hroot
  have hz := first228_third_sixteen Q h k z U (by simpa only [hT] using hroot)
  exact ⟨U,by simpa only [hz] using hT⟩

#print axioms first228_third_sixteen
#print axioms first228_prefix174_sixteen_shape
end N228RootPrefix174
