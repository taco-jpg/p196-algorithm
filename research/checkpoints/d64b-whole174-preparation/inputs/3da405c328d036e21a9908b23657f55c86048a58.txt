import P196.N228RootPrefix174.SixteenForced
import P196.N228RootPrefix17416.WholeAfterFifths

namespace N228RootPrefix174
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The same physical root cannot begin with the pair17,4 at any of the
three independent laps. The finite tail is arbitrary, including an empty tail.
This excludes one prefix family; it does not assert global nonexistence of First228. -/
theorem first228_no_prefix174
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4]++T := by
  intro hroot
  obtain ⟨U,hT⟩ := first228_prefix174_sixteen_shape Q h k T
    (by simpa only [List.cons_append,List.nil_append] using hroot)
  apply N228RootPrefix17416.first228_no_prefix17416 Q h k U
  simpa only [hT,List.cons_append,List.nil_append] using hroot

#print axioms first228_no_prefix174
end N228RootPrefix174
