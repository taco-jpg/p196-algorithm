import P196.SeamPeriod76.PhysicalNormalizationBridge.Locations

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11

def selectedIDs : List Nat := [376, 377, 392, 393, 394, 395, 411, 412, 413, 448, 449, 464, 465, 466, 467, 482, 483, 485, 500, 501, 502, 503, 517, 518, 519, 520, 521, 536, 537, 538, 539, 554, 555, 556, 557, 572, 573, 592, 593, 3611, 3666, 3667, 3718, 3775, 3776, 3887, 4052, 4107, 4108, 4160, 4217, 4218, 4273, 4326, 4327, 4328, 4329, 4380, 4436, 4437, 4438, 4489, 4493, 4545, 4546, 4547, 4548, 4549, 4601, 4657, 4658, 4713, 4714, 4766, 4767, 4768, 4769, 4822, 4879]

def CoordinateValid (l : Location) : Prop :=
  20 ≤ l.phase ∧ l.phase ≤ 32 ∧
  22 + displacement l.phase ≤ l.column ∧
  (if l.kind = .p then l.column < 40 + displacement l.phase
   else l.column ≤ 40 + displacement l.phase)

instance (l : Location) : Decidable (CoordinateValid l) := by
  unfold CoordinateValid; infer_instance

theorem coordinates_checked : selectedIDs.all (fun j =>
    match location j with
    | some l => decide (CoordinateValid l)
    | none => false) = true := by decide

theorem coordinate_valid {j : Nat} (hj : j ∈ selectedIDs) {l : Location}
    (hl : location j = some l) : CoordinateValid l := by
  have h := List.all_eq_true.mp coordinates_checked j hj
  simpa only [hl, decide_eq_true_eq] using h

private theorem phase_geometry_checked : ∀ t : Fin 13,
    (pieces (t.val + 20)).left.length = displacement (t.val + 20) := by decide

theorem phase_geometry (t : Nat) (ht : 20 ≤ t ∧ t ≤ 32) :
    (pieces t).left.length = displacement t := by
  have h := phase_geometry_checked ⟨t - 20, by omega⟩
  simpa only [show t - 20 + 20 = t by omega] using h

theorem junction_index_lt (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (t c : Nat) (ht : 20 ≤ t ∧ t ≤ 32)
    (hc : 22 + displacement t ≤ c ∧ c < 40 + displacement t) :
    c - 22 < (edge Q t).J.length := by
  have hl := phase_geometry t ht
  have hq := hQ t (by omega)
  change c - 22 < ((pieces t).left ++ Q (t % 76) ++ (pieces t).right).length
  rw [Nat.mod_eq_of_lt (by omega : t < 76)]
  simp only [List.length_append, hl, hq]
  omega

theorem junction_cut_le (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (t c : Nat) (ht : 20 ≤ t ∧ t ≤ 32)
    (hc : 22 + displacement t ≤ c ∧ c ≤ 40 + displacement t) :
    c - 22 ≤ (edge Q t).J.length := by
  have hl := phase_geometry t ht
  have hq := hQ t (by omega)
  change c - 22 ≤ ((pieces t).left ++ Q (t % 76) ++ (pieces t).right).length
  rw [Nat.mod_eq_of_lt (by omega : t < 76)]
  simp only [List.length_append, hl, hq]
  omega

theorem coeff_eq_seam (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (t c : Nat) (ht : 20 ≤ t ∧ t ≤ 32)
    (hc : 22 + displacement t ≤ c ∧ c < 40 + displacement t) :
    coeff (edge Q t) (c - 22) = (Q t).getD (c - (22 + displacement t)) 0 := by
  have hl := phase_geometry t ht
  have hq := hQ t (by omega)
  change (((pieces t).left ++ Q (t % 76)) ++ (pieces t).right).getD (c - 22) 0 = _
  rw [Nat.mod_eq_of_lt (by omega : t < 76)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp only [List.length_append, hl, hq]; omega)]
  rw [List.getElem?_append_right (by omega : (pieces t).left.length ≤ c - 22), hl]
  congr 2
  omega

theorem p27_42_is_seam17 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18) :
    valuation Q 503 = ((Q 27).getD 17 0 : Int) := by
  exact congrArg Int.ofNat (coeff_eq_seam Q hQ 27 42 (by decide) (by decide))

end N76PhysicalBridge
