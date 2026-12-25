import P196.N228RootPrefix17415.SixthExclusions
import P196.N228ClosingPrefix17415.SixthFourEighteen

namespace N228RootPrefix17415
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The actual closing edges supply a physical sixth in16..18.
Each value is excluded by its checked opening theorem on the same word. -/
theorem first228_no_prefix17415418
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,4,18]++T := by
  intro hroot
  obtain ⟨s,U,hT,hlo,hhi⟩ :=
    N228ClosingPrefix17415.first228_prefix17415418_sixth Q h k T hroot
  have hcases : s=16 ∨ s=17 ∨ s=18 := by omega
  rcases hcases with h16 | h17 | h18
  · subst s
    exact first228_no_prefix1741541816 Q h k U (by simpa only [hT] using hroot)
  · subst s
    exact first228_no_prefix1741541817 Q h k U (by simpa only [hT] using hroot)
  · subst s
    exact first228_no_prefix1741541818 Q h k U (by simpa only [hT] using hroot)

#print axioms first228_no_prefix17415418
end N228RootPrefix17415
