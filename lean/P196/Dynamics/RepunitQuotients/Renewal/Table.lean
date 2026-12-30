import P196.Dynamics.RepunitQuotients.Renewal.Pump

/-! The eleven literal rows and the four finite carry paths for each edge of the published X07 table. -/

namespace PaperX07Renewal

open Agent120.Neutral MultiCounterJunction LatticeBand

def row : Nat → Row
  | 0 => ⟨[16, 4, 7, 16, 9, 3, 0, 18], [15, 9, 9, 3, 0, 18], [15, 9, 2, 16, 9, 3, 0, 18], [15, 9, 2, 11, 14, 2], none, 1⟩
  | 1 => ⟨[7, 11, 11, 14, 6, 13, 3, 9], [15, 5, 9, 13, 3, 9], [15, 5, 12, 9, 6, 13, 3, 9], [15, 5, 12, 4, 7, 7], some 4, 0⟩
  | 2 => ⟨[15, 3, 4, 9, 14, 6, 8, 9], [10, 12, 9, 6, 8, 9], [10, 12, 4, 9, 14, 6, 8, 9], [10, 12, 4, 9, 14, 14], some 8, 1⟩
  | 3 => ⟨[6, 9, 7, 14, 4, 11, 14, 18], [0, 4, 2, 16, 14, 18], [0, 4, 7, 14, 4, 11, 14, 18], [0, 4, 7, 14, 4, 10, 13], none, 0⟩
  | 4 => ⟨[12, 18, 15, 8, 10, 3, 10, 17], [1, 8, 5, 13, 10, 17], [1, 8, 15, 8, 10, 3, 10, 17], [1, 8, 15, 8, 10, 1, 8], none, 1⟩
  | 5 => ⟨[3, 12, 15, 14, 9, 4, 4, 9], [9, 9, 13, 9, 5, 9], [9, 9, 14, 14, 9, 4, 4, 9], [9, 9, 14, 14, 9, 2, 9], some 16, 0⟩
  | 6 => ⟨[7, 5, 12, 9, 9, 9, 9, 9], [9, 9, 6, 9, 12, 9], [9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 6, 9], some 12, 0⟩
  | 7 => ⟨[14, 11, 4, 9, 9, 9, 9, 9], [9, 9, 14, 9, 4, 9], [9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 14, 9], some 4, 1⟩
  | 8 => ⟨[5, 7, 6, 14, 9, 9, 9, 9], [9, 9, 4, 4, 14, 14], [9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 4, 4, 14], none, 0⟩
  | 9 => ⟨[10, 14, 13, 8, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], none, 1⟩
  | _ => ⟨[1, 6, 9, 12, 17, 18, 18, 18], [18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18, 18, 18], some 18, 0⟩

def edge : Nat → Edge
  | 0 =>
      ⟨⟨1, 1, 9, true⟩,
        ⟨1, 1, 9, true⟩,
        ⟨1, 1, 9, true⟩,
        ⟨1, 1, 9, true⟩,
        ⟨0, 0, 2, true⟩,
        [0, 0, 1, 0, 0, 0, 1, 1],
        [0, 0, 0, 0, 1, 1],
        [0, 0, 1, 0, 0, 0, 1, 1],
        [0, 0, 1, 1, 0, 0],
        [15, 5, 12, 4, 7, 7],
        some 4⟩
  | 1 =>
      ⟨⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 0, 7, true⟩,
        [1, 1, 1, 0, 1, 0, 1, 1],
        [0, 1, 1, 0, 1, 1],
        [0, 1, 0, 0, 1, 0, 1, 1],
        [0, 1, 0, 0, 0, 0],
        [10, 12, 4, 9, 14, 14],
        some 8⟩
  | 2 =>
      ⟨⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨1, 0, 4, true⟩,
        [0, 0, 1, 1, 0, 0, 1, 1],
        [1, 0, 0, 0, 1, 1],
        [1, 0, 1, 1, 0, 0, 1, 1],
        [1, 0, 1, 1, 1, 0],
        [0, 4, 7, 14, 4, 10],
        some 13⟩
  | 3 =>
      ⟨⟨1, 0, 0, true⟩,
        ⟨1, 0, 8, true⟩,
        ⟨1, 0, 8, true⟩,
        ⟨1, 0, 8, true⟩,
        ⟨1, 1, 4, true⟩,
        [0, 0, 1, 0, 1, 1, 1, 0],
        [0, 0, 1, 1, 1, 0],
        [0, 0, 1, 0, 1, 1, 1, 0],
        [0, 0, 1, 0, 1, 1, 1],
        [1, 8, 15, 8, 10, 1, 8],
        none⟩
  | 4 =>
      ⟨⟨1, 0, 7, true⟩,
        ⟨1, 0, 7, true⟩,
        ⟨1, 0, 7, true⟩,
        ⟨1, 0, 7, true⟩,
        ⟨0, 0, 8, true⟩,
        [1, 1, 0, 1, 0, 1, 1, 0],
        [0, 0, 1, 1, 1, 0],
        [0, 1, 0, 1, 0, 1, 1, 0],
        [0, 1, 0, 1, 0, 0, 0],
        [9, 9, 14, 14, 9, 2, 9],
        some 16⟩
  | 5 =>
      ⟨⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        [1, 1, 1, 0, 0, 0, 1, 1],
        [1, 1, 0, 0, 1, 1],
        [1, 1, 1, 0, 0, 0, 1, 1],
        [1, 1, 1, 0, 0, 1, 1],
        [9, 9, 9, 9, 9, 6, 9],
        some 12⟩
  | 6 =>
      ⟨⟨1, 0, 0, true⟩,
        ⟨1, 0, 9, true⟩,
        ⟨1, 0, 9, true⟩,
        ⟨1, 0, 9, true⟩,
        ⟨0, 1, 0, true⟩,
        [0, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 1],
        [9, 9, 9, 9, 9, 14, 9],
        some 4⟩
  | 7 =>
      ⟨⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨0, 1, 0, true⟩,
        ⟨1, 0, 9, true⟩,
        [1, 0, 1, 1, 1, 1, 1, 1],
        [1, 1, 0, 0, 1, 1],
        [1, 1, 1, 1, 1, 1, 1, 1],
        [1, 1, 1, 1, 1, 0, 0],
        [9, 9, 9, 9, 9, 4, 4],
        some 14⟩
  | 8 =>
      ⟨⟨1, 0, 0, true⟩,
        ⟨1, 0, 9, true⟩,
        ⟨1, 0, 4, true⟩,
        ⟨1, 0, 9, true⟩,
        ⟨1, 1, 5, true⟩,
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 1, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 1],
        [9, 9, 9, 9, 9, 9, 9, 9],
        none⟩
  | _ =>
      ⟨⟨0, 0, 9, true⟩,
        ⟨0, 0, 9, true⟩,
        ⟨0, 0, 9, true⟩,
        ⟨0, 0, 9, true⟩,
        ⟨0, 0, 9, true⟩,
        [1, 1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0],
        [18, 18, 18, 18, 18, 18, 18, 18],
        some 18⟩

/-- The finite data are checked by the kernel, then used in `pump_run` for arbitrary words. -/
theorem table_checked : ∀ t : Fin 10, edgeCheck (row t.val) (row (t.val + 1)) (edge t.val) = true := by
  decide +kernel

/-- Acceptance and exact target shapes of all ten edges, including both parity changes. -/
theorem centres_checked : ∀ t : Fin 10,
    TAccept 10 (row t.val).gamma (row t.val).mid (edge t.val).centreOut
      (edge t.val).endState true ∧ TargetShape (row t.val) (row (t.val + 1)) (edge t.val) := by
  decide +kernel

/-- Each published row transition holds for every finite string of X/Y blocks. -/
theorem row_step (t : Nat) (ht : t < 10) (bs : List Bool) :
    ¬ IsPal 10 (val 10 (word (row t) bs)) ∧
      step 10 (val 10 (word (row t) bs)) = val 10 (word (row (t + 1)) bs) := by
  exact pump_numeric (table_checked ⟨t, ht⟩) (centres_checked ⟨t, ht⟩).1
    (targetShape_sound (centres_checked ⟨t, ht⟩).2) bs

/-- Row zero already denotes the first sum of a realizing input, so this is ten more steps. -/
theorem row_orbit (t : Nat) (ht : t ≤ 10) (bs : List Bool) :
    orbit 10 (val 10 (word (row 0) bs)) t = val 10 (word (row t) bs) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [orbit_succ, ih (by omega), (row_step t (by omega) bs).2]

theorem intermediate_nonpal (t : Nat) (ht : t < 10) (bs : List Bool) :
    ¬ IsPal 10 (orbit 10 (val 10 (word (row 0) bs)) t) := by
  rw [row_orbit t (by omega)]
  exact (row_step t ht bs).1

#print axioms row_step
#print axioms row_orbit
#print axioms intermediate_nonpal

end PaperX07Renewal
