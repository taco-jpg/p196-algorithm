import P196.N228RootPrefix17415.NinePairs
import P196.N228RootPrefix17415.FourNineExclusion
import P196.N228RootPrefix17415.FiveZeroExclusion
import P196.N228RootPrefix17415.FourEighteenExclusion
import P196.N228ClosingPrefix17415.FourthFiveFifthOne
import P196.N228RootPrefix17415.FourteenExclusion
import P196.N228RootPrefix17415.EighteenExclusion

namespace N228RootPrefix17415
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The actual physical nine-pair cover is exhausted by the whole-prefix
exclusions, using the same root and the same remaining finite word. -/
theorem first228_no_prefix17415
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15]++T := by
  intro hroot
  obtain ⟨a,b,U,rfl,hab⟩ := first228_prefix17415_nine_pairs Q h k T hroot
  simp only [closingCompatiblePairs, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at hab
  rcases hab with h49 | h418 | h50 | h51 | h149 | h1410 | h1814 | h1815 | h1816
  · rcases h49 with ⟨rfl,rfl⟩
    exact first228_no_prefix1741549 Q h k U hroot
  · rcases h418 with ⟨rfl,rfl⟩
    exact first228_no_prefix17415418 Q h k U hroot
  · rcases h50 with ⟨rfl,rfl⟩
    exact first228_no_prefix1741550 Q h k U hroot
  · rcases h51 with ⟨rfl,rfl⟩
    exact N228ClosingPrefix17415.first228_no_prefix1741551 Q h k U hroot
  · rcases h149 with ⟨rfl,rfl⟩
    exact first228_no_prefix1741514 Q h k (9::U) (by simpa using hroot)
  · rcases h1410 with ⟨rfl,rfl⟩
    exact first228_no_prefix1741514 Q h k (10::U) (by simpa using hroot)
  · rcases h1814 with ⟨rfl,rfl⟩
    exact first228_no_prefix1741518 Q h k (14::U) (by simpa using hroot)
  · rcases h1815 with ⟨rfl,rfl⟩
    exact first228_no_prefix1741518 Q h k (15::U) (by simpa using hroot)
  · rcases h1816 with ⟨rfl,rfl⟩
    exact first228_no_prefix1741518 Q h k (16::U) (by simpa using hroot)

#print axioms first228_no_prefix17415
end N228RootPrefix17415
