import P196.N228RootPrefix17415.NinePairs
import P196.N228ClosingPrefix17415.EighteenFifteenClosingExclusion
import P196.N228ClosingPrefix17415.EighteenSixteenExclusion

namespace N228RootPrefix17415
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The physical fifth cell is supplied by the checked nine-pair cover.
The three whole closing-chain exclusions remove every possible value. -/
theorem first228_no_prefix1741518
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,18]++T := by
  intro hroot
  obtain ⟨a,b,U,hT,hab⟩ := first228_prefix17415_nine_pairs Q h k (18::T)
    (by simpa using hroot)
  simp only [List.cons.injEq] at hT
  rcases hT with ⟨ha,hT⟩
  subst a
  subst T
  have hb : b=14 ∨ b=15 ∨ b=16 := by
    simp only [closingCompatiblePairs, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at hab
    omega
  rcases hb with rfl | rfl | rfl
  · exact N228ClosingPrefix17415.first228_no_prefix174151814 Q h k U
      (by simpa using hroot)
  · exact N228ClosingPrefix17415.first228_no_prefix174151815 Q h k U
      (by simpa using hroot)
  · exact N228ClosingPrefix17415.first228_no_prefix174151816 Q h k U
      (by simpa using hroot)

#print axioms first228_no_prefix1741518
end N228RootPrefix17415
