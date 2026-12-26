import P196.DigitCarry.Normalization.RootedSymmetry.Period8
import P196.DigitCarry.Charges.FoldedWordsMod11.Rooted

/-! The phase-zero all-interior-width T-star symmetry theorem from
calculation/digit-carry/carries/automorphisms-and-root-rigidity/tstar_symmetry.py. -/
namespace PaperRootedSymmetry
open Agent120.Neutral
open PaperMod11

theorem exterior12_bound : ∀ p ∈ B34, p ≤ 18 := by
  intro p hp
  simp [B34] at hp
  omega

theorem exterior12_final : (norm 10 B34 0).2 = 0 := by decide

theorem exterior12_mismatches (a : Nat → Nat → Nat) (c : Nat) (hc : c ≤ 1)
    (he : stateMap a B34 0 = (stateMap a B34.reverse c).reverse) :
    a 0 0 = a 1 0 ∧ a 0 12 = a 1 12 ∧ a 0 13 = a 1 13 ∧
    a 0 4 = a 1 4 ∧ a 0 5 = a 1 5 ∧ a 0 6 = a 1 6 ∧
    a 0 7 = a 1 7 ∧ a 0 18 = a 1 18 := by
  have e1 := congrArg (fun w : List Nat => w.getD 1 0) he
  have e4 := congrArg (fun w : List Nat => w.getD 4 0) he
  have e5 := congrArg (fun w : List Nat => w.getD 5 0) he
  have e9 := congrArg (fun w : List Nat => w.getD 9 0) he
  have e10 := congrArg (fun w : List Nat => w.getD 10 0) he
  have e17 := congrArg (fun w : List Nat => w.getD 17 0) he
  have e18 := congrArg (fun w : List Nat => w.getD 18 0) he
  have e21 := congrArg (fun w : List Nat => w.getD 21 0) he
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  all_goals
    change a 1 4 = a 0 4 at e1
    change a 0 7 = a 1 7 at e4
    change a 0 12 = a 1 12 at e5
    change a 1 13 = a 0 13 at e9
    change a 1 0 = a 0 0 at e10
    change a 1 6 = a 0 6 at e17
    change a 0 5 = a 1 5 at e18
    change a 0 18 = a 1 18 at e21
    exact ⟨e10.symm, e5, e9.symm, e1.symm, e18, e17.symm, e4, e21⟩

theorem exterior12_digit_rigidity {π a} (h : LocalLift π a) (c : Nat) (hc : c ≤ 1)
    (he : stateMap a B34 0 = (stateMap a B34.reverse c).reverse) :
    ∀ d, d < 10 → π d = d := by
  obtain ⟨m0,m2,m3,m4,m5,m6,m7,m8⟩ := exterior12_mismatches a c hc he
  have e0 := adjacent_of_mismatch h 0 (by decide) (by decide) m0
  have e2 := adjacent_of_mismatch h 12 (by decide) (by decide) m2
  have e3 := adjacent_of_mismatch h 13 (by decide) (by decide) m3
  have e4 := adjacent_of_mismatch h 4 (by decide) (by decide) m4
  have e5 := adjacent_of_mismatch h 5 (by decide) (by decide) m5
  have e6 := adjacent_of_mismatch h 6 (by decide) (by decide) m6
  have e7 := adjacent_of_mismatch h 7 (by decide) (by decide) m7
  have e8 := adjacent_of_mismatch h 18 (by decide) (by decide) m8
  change π 1 = π 0 + 1 at e0
  change π 3 = π 2 + 1 at e2
  change π 4 = π 3 + 1 at e3
  change π 5 = π 4 + 1 at e4
  change π 6 = π 5 + 1 at e5
  change π 7 = π 6 + 1 at e6
  change π 8 = π 7 + 1 at e7
  change π 9 = π 8 + 1 at e8
  have z := fixes_zero h
  have n := fixes_nine h
  intro d hd
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The genuine B34 phase-zero exterior forces identity for every bounded
interior word, including every width of the published T-star family. -/
theorem period12_all_interiors_rigidity {π a} (h : LocalLift π a)
    (C : List Nat) (hC : ∀ p ∈ C, p ≤ 18)
    (hpal : stateMap a (B34 ++ C ++ B34.reverse) 0 =
      (stateMap a (B34 ++ C ++ B34.reverse) 0).reverse) :
    (∀ d, d < 10 → π d = d) ∧
      (∀ c p, c ≤ 1 → p ≤ 18 → a c p = p) := by
  have hc : (norm 10 C 0).2 ≤ 1 :=
    norm_carry_le_one 10 (by decide) C 0 (by simpa using hC) (by decide)
  simp only [stateMap_append, norm_append, exterior12_final] at hpal
  have he := mirrored_exterior_eq (stateMap a B34 0) (stateMap a C 0)
    (stateMap a B34.reverse (norm 10 C 0).2) (by simp) hpal
  have hi := exterior12_digit_rigidity h (norm 10 C 0).2 hc he
  exact ⟨hi, coefficients_identity h hi⟩

theorem period12_transformed_word_eq {π a} (h : LocalLift π a)
    (C : List Nat) (hC : ∀ p ∈ C, p ≤ 18)
    (hpal : stateMap a (B34 ++ C ++ B34.reverse) 0 =
      (stateMap a (B34 ++ C ++ B34.reverse) 0).reverse) :
    stateMap a (B34 ++ C ++ B34.reverse) 0 = B34 ++ C ++ B34.reverse := by
  have hi := (period12_all_interiors_rigidity h C hC hpal).1
  apply stateMap_identity h hi _ _ 0 (by decide)
  intro p hp
  simp only [List.mem_append, List.mem_reverse] at hp
  rcases hp with (hp | hp) | hp
  · exact exterior12_bound p hp
  · exact hC p hp
  · exact exterior12_bound p hp

end PaperRootedSymmetry
