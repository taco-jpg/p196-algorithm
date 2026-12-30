import P196.CarryPreimageTransducers.IntervalPreimage.Affine

/-! The six actual affine/carry cases, with no coefficient enumeration.
Their exact closed integer preimages are normalized into a disjoint union. -/

namespace P196.PaperIntervalPreimage

def preimagePiece (b : Int) (F : Frame) (r : Regime) (c : Bool) (I : Interval) : Interval :=
  let R := region b r
  let m := slope F
  let k := intercept b F c r
  ⟨max (max R.lo (b * F.high - carryBit c)) (-((k - I.lo) / m)),
    min (min R.hi (b * (F.high + 1) - 1 - carryBit c)) ((I.hi - k) / m)⟩

theorem contains_preimagePiece_affine (b : Int) (F : Frame) (hb : 2 ≤ b)
    (r : Regime) (c : Bool) (I : Interval) (x : Int) :
    (preimagePiece b F r c I).Contains x ↔
      (region b r).Contains x ∧ (x + carryBit c) / b = F.high ∧
        I.Contains (slope F * x + intercept b F c r) := by
  have hc := demanded_carry_interval b F.high x (carryBit c) (by omega)
  have hi := affine_inverse_interval (slope F) (intercept b F c r) I.lo I.hi x (slope_pos F)
  dsimp only [preimagePiece, Interval.Contains] at *
  omega

theorem contains_preimagePiece (b : Int) (F : Frame) (hb : 2 ≤ b) (hv : F.Valid b)
    (r : Regime) (c : Bool) (I : Interval) (x : Int) :
    (preimagePiece b F r c I).Contains x ↔
      (region b r).Contains x ∧ (x + carryBit c) / b = F.high ∧
        I.Contains (value b F x c) := by
  rw [contains_preimagePiece_affine b F hb]
  constructor
  · rintro ⟨hr, hc, hi⟩
    exact ⟨hr, hc, (transition_affine b F hb hv r x c hr).symm ▸ hi⟩
  · rintro ⟨hr, hc, hi⟩
    exact ⟨hr, hc, (transition_affine b F hb hv r x c hr) ▸ hi⟩

def carries : List Bool := [false, true]

theorem mem_carries (c : Bool) : c ∈ carries := by cases c <;> simp [carries]

def pieces (b : Int) (F : Frame) (Is : List Interval) : List Interval :=
  regimes.flatMap (fun r => carries.flatMap (fun c => Is.map (preimagePiece b F r c)))

def preimage (b : Int) (F : Frame) (Is : List Interval) : List Interval :=
  normalize (pieces b F Is)

theorem contains_pieces (b : Int) (F : Frame) (Is : List Interval) (x : Int) :
    Contains (pieces b F Is) x ↔
      ∃ r c I, I ∈ Is ∧ (preimagePiece b F r c I).Contains x := by
  constructor
  · rintro ⟨J, hJ, hx⟩
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hJ
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hr
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hc
    exact ⟨r, c, I, hI, hx⟩
  · rintro ⟨r, c, I, hI, hx⟩
    refine ⟨preimagePiece b F r c I, ?_, hx⟩
    exact List.mem_flatMap.mpr ⟨r, mem_regimes r,
      List.mem_flatMap.mpr ⟨c, mem_carries c, List.mem_map.mpr ⟨I, hI, rfl⟩⟩⟩

/-- Exact soundness and completeness against the original modular local
transition. The carry remains binary, and no temporal closure is assumed. -/
theorem preimage_exact (b : Int) (F : Frame) (hb : 2 ≤ b) (hv : F.Valid b)
    (Is : List Interval) (x : Int) :
    Contains (preimage b F Is) x ↔
      ∃ c y, Transition b F x c y ∧ Contains Is y := by
  rw [preimage, contains_normalize, contains_pieces]
  constructor
  · rintro ⟨r, c, I, hI, hx⟩
    have hh := (contains_preimagePiece b F hb hv r c I x).mp hx
    refine ⟨c, value b F x c, ?_, I, hI, hh.2.2⟩
    exact ⟨(regions_cover b x hb).mpr ⟨r, hh.1⟩,
      value_bounded b F hb hv x c, hh.2.1, rfl⟩
  · rintro ⟨c, y, ht, I, hI, hy⟩
    obtain ⟨r, hr⟩ := (regions_cover b x hb).mp ht.1
    refine ⟨r, c, I, hI, (contains_preimagePiece b F hb hv r c I x).mpr ?_⟩
    exact ⟨hr, ht.2.2.1, ht.2.2.2 ▸ hy⟩

theorem preimage_valid (b : Int) (F : Frame) (Is : List Interval) :
    Valid (preimage b F Is) := normalize_valid _

theorem preimage_separated (b : Int) (F : Frame) (Is : List Interval) :
    Separated (preimage b F Is) := normalize_separated _

theorem preimage_bounded (b : Int) (F : Frame) (hb : 2 ≤ b) (hv : F.Valid b)
    (Is : List Interval) (x : Int) (hx : Contains (preimage b F Is) x) :
    (legalRange b).Contains x := by
  obtain ⟨_, _, ht, _⟩ := (preimage_exact b F hb hv Is x).mp hx
  exact ht.1

theorem preimage_empty_iff (b : Int) (F : Frame) (hb : 2 ≤ b) (hv : F.Valid b)
    (Is : List Interval) : preimage b F Is = [] ↔
      ¬∃ x c y, Transition b F x c y ∧ Contains Is y := by
  rw [valid_empty_iff _ (preimage_valid b F Is)]
  simp only [preimage_exact b F hb hv]

end P196.PaperIntervalPreimage
