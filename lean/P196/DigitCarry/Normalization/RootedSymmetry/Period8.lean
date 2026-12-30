import P196.DigitCarry.Normalization.RootedSymmetry.Local

/-! The all-centre rooted p8 rigidity theorem of
calculation/digit-carry/carries/automorphisms-and-root-rigidity/rigidity_proof.md. -/
namespace PaperRootedSymmetry
open Agent120.Neutral

def exterior8 : List Nat :=
  [17,5,0,1,13,4,14,12,9,8,15,16,17,13,17,9,1,4,4,11,8,16,0,9,
   14,11,9,11,6,13,18,9,4,7,17,15,9,7,13]

theorem exterior8_bound : ∀ p ∈ exterior8, p ≤ 18 := by
  intro p hp
  simp [exterior8] at hp
  omega

theorem exterior8_final : (norm 10 exterior8 0).2 = 1 := by decide

theorem exterior8_mismatches (a : Nat → Nat → Nat) (c : Nat) (hc : c ≤ 1)
    (he : stateMap a exterior8 0 = (stateMap a exterior8.reverse c).reverse) :
    a 0 1 = a 1 1 ∧ a 0 12 = a 1 12 ∧ a 0 13 = a 1 13 ∧
    a 0 14 = a 1 14 ∧ a 0 5 = a 1 5 ∧ a 0 17 = a 1 17 ∧ a 0 18 = a 1 18 := by
  have e1 := congrArg (fun w : List Nat => w.getD 1 0) he
  have e3 := congrArg (fun w : List Nat => w.getD 3 0) he
  have e6 := congrArg (fun w : List Nat => w.getD 6 0) he
  have e7 := congrArg (fun w : List Nat => w.getD 7 0) he
  have e14 := congrArg (fun w : List Nat => w.getD 14 0) he
  have e29 := congrArg (fun w : List Nat => w.getD 29 0) he
  have e30 := congrArg (fun w : List Nat => w.getD 30 0) he
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  all_goals
    change a 1 5 = a 0 5 at e1
    change a 0 1 = a 1 1 at e3
    change a 0 14 = a 1 14 at e6
    change a 1 12 = a 0 12 at e7
    change a 1 17 = a 0 17 at e14
    change a 0 13 = a 1 13 at e29
    change a 1 18 = a 0 18 at e30
    exact ⟨e3, e7.symm, e29, e6, e1.symm, e14.symm, e30.symm⟩

theorem adjacent_of_mismatch {π a} (h : LocalLift π a)
    (p : Nat) (hp : p ≤ 18) (hr : p % 10 ≤ 8) (he : a 0 p = a 1 p) :
    π (p % 10 + 1) = π (p % 10) + 1 := by
  have h0 := h.intertwines 0 p (by decide) hp
  have h1 := h.intertwines 1 p (by decide) hp
  have hm : (p + 1) % 10 = p % 10 + 1 := by omega
  have hd : (p + 1) / 10 = p / 10 := by omega
  simp only [Nat.add_zero] at h0
  rw [hm, hd] at h1
  omega

theorem exterior8_digit_rigidity {π a} (h : LocalLift π a) (c : Nat) (hc : c ≤ 1)
    (he : stateMap a exterior8 0 = (stateMap a exterior8.reverse c).reverse) :
    ∀ d, d < 10 → π d = d := by
  obtain ⟨m1,m2,m3,m4,m5,m7,m8⟩ := exterior8_mismatches a c hc he
  have e1 := adjacent_of_mismatch h 1 (by decide) (by decide) m1
  have e2 := adjacent_of_mismatch h 12 (by decide) (by decide) m2
  have e3 := adjacent_of_mismatch h 13 (by decide) (by decide) m3
  have e4 := adjacent_of_mismatch h 14 (by decide) (by decide) m4
  have e5 := adjacent_of_mismatch h 5 (by decide) (by decide) m5
  have e7 := adjacent_of_mismatch h 17 (by decide) (by decide) m7
  have e8 := adjacent_of_mismatch h 18 (by decide) (by decide) m8
  change π 2 = π 1 + 1 at e1
  change π 3 = π 2 + 1 at e2
  change π 4 = π 3 + 1 at e3
  change π 5 = π 4 + 1 at e4
  change π 6 = π 5 + 1 at e5
  change π 8 = π 7 + 1 at e7
  change π 9 = π 8 + 1 at e8
  have z := fixes_zero h
  have n := fixes_nine h
  have hp7 : π 7 = 7 := by omega
  have hp8 : π 8 = 8 := by omega
  have hb6 := h.digit_bound 6 (by decide)
  have hn1 : π 1 ≠ 0 := by
    intro hh
    have hh' : π 1 = π 0 := by omega
    have hx := h.digit_injective 1 0 (by decide) (by decide) hh'
    omega
  have hn7 : π 6 ≠ 7 := by
    intro hh
    have hh' : π 6 = π 7 := by omega
    have hx := h.digit_injective 6 7 (by decide) (by decide) hh'
    omega
  have hn8 : π 6 ≠ 8 := by
    intro hh
    have hh' : π 6 = π 8 := by omega
    have hx := h.digit_injective 6 8 (by decide) (by decide) hh'
    omega
  have hn9 : π 6 ≠ 9 := by
    intro hh
    have hh' : π 6 = π 9 := by omega
    have hx := h.digit_injective 6 9 (by decide) (by decide) hh'
    omega
  intro d hd
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Every bounded centre, with no length cap.  In particular this covers all
palindromic physically realizable centres in the source paper. -/
theorem period8_all_centres_rigidity {π a} (h : LocalLift π a)
    (C : List Nat) (hC : ∀ p ∈ C, p ≤ 18)
    (hpal : stateMap a (exterior8 ++ C ++ exterior8.reverse) 0 =
      (stateMap a (exterior8 ++ C ++ exterior8.reverse) 0).reverse) :
    (∀ d, d < 10 → π d = d) ∧
      (∀ c p, c ≤ 1 → p ≤ 18 → a c p = p) := by
  have hc : (norm 10 C 1).2 ≤ 1 :=
    norm_carry_le_one 10 (by decide) C 1 (by simpa using hC) (by decide)
  simp only [stateMap_append, norm_append, exterior8_final] at hpal
  have he := mirrored_exterior_eq (stateMap a exterior8 0) (stateMap a C 1)
    (stateMap a exterior8.reverse (norm 10 C 1).2) (by simp) hpal
  have hi := exterior8_digit_rigidity h (norm 10 C 1).2 hc he
  exact ⟨hi, coefficients_identity h hi⟩

theorem period8_transformed_word_eq {π a} (h : LocalLift π a)
    (C : List Nat) (hC : ∀ p ∈ C, p ≤ 18)
    (hpal : stateMap a (exterior8 ++ C ++ exterior8.reverse) 0 =
      (stateMap a (exterior8 ++ C ++ exterior8.reverse) 0).reverse) :
    stateMap a (exterior8 ++ C ++ exterior8.reverse) 0 =
      exterior8 ++ C ++ exterior8.reverse := by
  have hi := (period8_all_centres_rigidity h C hC hpal).1
  apply stateMap_identity h hi _ _ 0 (by decide)
  intro p hp
  simp only [List.mem_append, List.mem_reverse] at hp
  rcases hp with (hp | hp) | hp
  · exact exterior8_bound p hp
  · exact hC p hp
  · exact exterior8_bound p hp

end PaperRootedSymmetry
