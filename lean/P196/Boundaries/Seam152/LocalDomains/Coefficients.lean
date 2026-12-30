import P196.Boundaries.Seam152.LocalDomains.Facts

/-! Direct actual-seam domains, reusing the imported sixteen algebraic fields.
Every literal coordinate and domain is tied to those fields by a proof. -/
namespace N152LocalDomains

open Agent120.Neutral MovingWall N76AssemblyMod11 N76PhysicalBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem coefficientAt_seam (Q : Nat → List Nat) (t i : Nat)
    (ht : t < 76) (hQ : (Q t).length = 18) (hi : i < 18) :
    coefficientAt Q t (22 + displacement t + i) = ((Q t).getD i 0 : Int) := by
  unfold coefficientAt
  apply congrArg Int.ofNat
  change ((((pieces t).left ++ Q (t % 76) ++ (pieces t).right) ++
    (pieces t).V).getD (22 + displacement t + i - 22) 0) = (Q t).getD i 0
  have hd : 22 + displacement t + i - 22 = displacement t + i := by omega
  simp only [Nat.mod_eq_of_lt ht, hd, List.append_assoc,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [source_left_length t ht]; omega)]
  rw [source_left_length t ht, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by rw [hQ]; exact hi)]

private theorem nat_mem_of_cast {n : Nat} {xs : List Nat}
    (h : (n : Int) ∈ xs.map Int.ofNat) : n ∈ xs := by
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h
  have hxn : x = n := Int.ofNat_inj.mp he
  simpa only [hxn] using hx

def coefficientDomains : List (Nat × Nat × List Nat) := [
  (20, 16, [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13]),
  (20, 17, [4, 13]),
  (21, 17, [0, 2, 5, 7]),
  (22, 17, [0, 1, 4, 5, 10, 11, 14, 15]),
  (24, 16, [0, 1, 5, 6, 10, 11]),
  (24, 17, [4, 13]),
  (25, 16, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17]),
  (25, 17, [0, 5]),
  (26, 17, [1, 10]),
  (27, 17, [0, 5]),
  (28, 16, [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16]),
  (28, 17, [1, 10]),
  (29, 17, [1, 2, 4, 6, 7]),
  (30, 17, [3, 4, 8, 9, 13, 14]),
  (32, 16, [0, 1, 4, 5, 10, 11, 14, 15]),
  (32, 17, [1, 10])]

theorem window_coefficient_domains (Q : Nat → List Nat)
    (hQ : WindowWidth Q) (hE : WindowAccepted Q) :
    ∀ t i allowed, (t, i, allowed) ∈ coefficientDomains →
      (Q t).getD i 0 ∈ allowed := by
  have hd := window_narrowed_domains Q hQ hE
  intro t i allowed hm
  simp only [coefficientDomains, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 20).getD 16 0 : Int) ∈ ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13] : List Int)
    have he : fullVal Q 376 = ((Q 20).getD 16 0 : Int) := by
      rw [fullVal_376]
      exact coefficientAt_seam Q 20 16 (by decide) (hQ 20 (by decide)) (by decide)
    rw [← he]
    exact hd.d376
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 20).getD 17 0 : Int) ∈ ([4, 13] : List Int)
    have he : fullVal Q 377 = ((Q 20).getD 17 0 : Int) := by
      rw [fullVal_377]
      exact coefficientAt_seam Q 20 17 (by decide) (hQ 20 (by decide)) (by decide)
    rw [← he]
    exact hd.d377
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 21).getD 17 0 : Int) ∈ ([0, 2, 5, 7] : List Int)
    have he : fullVal Q 395 = ((Q 21).getD 17 0 : Int) := by
      rw [fullVal_395]
      exact coefficientAt_seam Q 21 17 (by decide) (hQ 21 (by decide)) (by decide)
    rw [← he]
    exact hd.d395
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 22).getD 17 0 : Int) ∈ ([0, 1, 4, 5, 10, 11, 14, 15] : List Int)
    have he : fullVal Q 413 = ((Q 22).getD 17 0 : Int) := by
      rw [fullVal_413]
      exact coefficientAt_seam Q 22 17 (by decide) (hQ 22 (by decide)) (by decide)
    rw [← he]
    exact hd.d413
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 24).getD 16 0 : Int) ∈ ([0, 1, 5, 6, 10, 11] : List Int)
    have he : fullVal Q 448 = ((Q 24).getD 16 0 : Int) := by
      rw [fullVal_448]
      exact coefficientAt_seam Q 24 16 (by decide) (hQ 24 (by decide)) (by decide)
    rw [← he]
    exact hd.d448
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 24).getD 17 0 : Int) ∈ ([4, 13] : List Int)
    have he : fullVal Q 449 = ((Q 24).getD 17 0 : Int) := by
      rw [fullVal_449]
      exact coefficientAt_seam Q 24 17 (by decide) (hQ 24 (by decide)) (by decide)
    rw [← he]
    exact hd.d449
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 25).getD 16 0 : Int) ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] : List Int)
    have he : fullVal Q 466 = ((Q 25).getD 16 0 : Int) := by
      rw [fullVal_466]
      exact coefficientAt_seam Q 25 16 (by decide) (hQ 25 (by decide)) (by decide)
    rw [← he]
    exact hd.d466
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 25).getD 17 0 : Int) ∈ ([0, 5] : List Int)
    have he : fullVal Q 467 = ((Q 25).getD 17 0 : Int) := by
      rw [fullVal_467]
      exact coefficientAt_seam Q 25 17 (by decide) (hQ 25 (by decide)) (by decide)
    rw [← he]
    exact hd.d467
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 26).getD 17 0 : Int) ∈ ([1, 10] : List Int)
    have he : fullVal Q 485 = ((Q 26).getD 17 0 : Int) := by
      rw [fullVal_485]
      exact coefficientAt_seam Q 26 17 (by decide) (hQ 26 (by decide)) (by decide)
    rw [← he]
    exact hd.d485
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 27).getD 17 0 : Int) ∈ ([0, 5] : List Int)
    have he : fullVal Q 503 = ((Q 27).getD 17 0 : Int) := by
      rw [fullVal_503]
      exact coefficientAt_seam Q 27 17 (by decide) (hQ 27 (by decide)) (by decide)
    rw [← he]
    exact hd.d503
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 28).getD 16 0 : Int) ∈ ([0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16] : List Int)
    have he : fullVal Q 520 = ((Q 28).getD 16 0 : Int) := by
      rw [fullVal_520]
      exact coefficientAt_seam Q 28 16 (by decide) (hQ 28 (by decide)) (by decide)
    rw [← he]
    exact hd.d520
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 28).getD 17 0 : Int) ∈ ([1, 10] : List Int)
    have he : fullVal Q 521 = ((Q 28).getD 17 0 : Int) := by
      rw [fullVal_521]
      exact coefficientAt_seam Q 28 17 (by decide) (hQ 28 (by decide)) (by decide)
    rw [← he]
    exact hd.d521
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 29).getD 17 0 : Int) ∈ ([1, 2, 4, 6, 7] : List Int)
    have he : fullVal Q 539 = ((Q 29).getD 17 0 : Int) := by
      rw [fullVal_539]
      exact coefficientAt_seam Q 29 17 (by decide) (hQ 29 (by decide)) (by decide)
    rw [← he]
    exact hd.d539
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 30).getD 17 0 : Int) ∈ ([3, 4, 8, 9, 13, 14] : List Int)
    have he : fullVal Q 557 = ((Q 30).getD 17 0 : Int) := by
      rw [fullVal_557]
      exact coefficientAt_seam Q 30 17 (by decide) (hQ 30 (by decide)) (by decide)
    rw [← he]
    exact hd.d557
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 32).getD 16 0 : Int) ∈ ([0, 1, 4, 5, 10, 11, 14, 15] : List Int)
    have he : fullVal Q 592 = ((Q 32).getD 16 0 : Int) := by
      rw [fullVal_592]
      exact coefficientAt_seam Q 32 16 (by decide) (hQ 32 (by decide)) (by decide)
    rw [← he]
    exact hd.d592
  · rcases h with ⟨rfl, rfl, rfl⟩
    apply nat_mem_of_cast
    change ((Q 32).getD 17 0 : Int) ∈ ([1, 10] : List Int)
    have he : fullVal Q 593 = ((Q 32).getD 17 0 : Int) := by
      rw [fullVal_593]
      exact coefficientAt_seam Q 32 17 (by decide) (hQ 32 (by decide)) (by decide)
    rw [← he]
    exact hd.d593

def coefficientBounds : List (Nat × Nat × Nat × Nat) := [
  (20, 16, 0, 13),
  (20, 17, 4, 13),
  (21, 17, 0, 7),
  (22, 17, 0, 15),
  (24, 16, 0, 11),
  (24, 17, 4, 13),
  (25, 16, 0, 17),
  (25, 17, 0, 5),
  (26, 17, 1, 10),
  (27, 17, 0, 5),
  (28, 16, 0, 16),
  (28, 17, 1, 10),
  (29, 17, 1, 7),
  (30, 17, 3, 14),
  (32, 16, 0, 15),
  (32, 17, 1, 10)]

private theorem domain_bounds_link : coefficientBounds.all (fun b =>
    coefficientDomains.any (fun d => decide
      (b.1 = d.1 ∧ b.2.1 = d.2.1 ∧
        ∀ x ∈ d.2.2, b.2.2.1 ≤ x ∧ x ≤ b.2.2.2))) = true := by
  decide +kernel

theorem window_coefficient_bounds (Q : Nat → List Nat)
    (hQ : WindowWidth Q) (hE : WindowAccepted Q) :
    ∀ t i lo hi, (t, i, lo, hi) ∈ coefficientBounds →
      lo ≤ (Q t).getD i 0 ∧ (Q t).getD i 0 ≤ hi := by
  intro t i lo hi hm
  have hb := List.all_eq_true.mp domain_bounds_link (t, i, lo, hi) hm
  obtain ⟨d, hd, hv⟩ := List.any_eq_true.mp hb
  have he := of_decide_eq_true hv
  rcases he with ⟨hp, hi', hbounds⟩
  apply hbounds
  have hx := window_coefficient_domains Q hQ hE d.1 d.2.1 d.2.2 hd
  simpa only [← hp, ← hi'] using hx

theorem coefficientDomains_length : coefficientDomains.length = 16 := by decide
theorem coefficientBounds_length : coefficientBounds.length = 16 := by decide

end N152LocalDomains

#print axioms N152LocalDomains.coefficientAt_seam
#print axioms N152LocalDomains.window_coefficient_domains
#print axioms N152LocalDomains.window_coefficient_bounds
#print axioms N152LocalDomains.coefficientDomains_length
#print axioms N152LocalDomains.coefficientBounds_length
