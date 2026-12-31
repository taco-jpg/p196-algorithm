import Std

/-! Finite unions of closed integer intervals. Normalization removes empty
intervals, sorts them and merges both overlaps and adjacent integer pieces.
Every operation is interpreted by exact integer membership. -/

namespace P196.PaperIntervalPreimage

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Interval.Contains (I : Interval) (x : Int) : Prop := I.lo ≤ x ∧ x ≤ I.hi
def Interval.Valid (I : Interval) : Prop := I.lo ≤ I.hi
def Contains (Is : List Interval) (x : Int) : Prop := ∃ I ∈ Is, I.Contains x
def Valid (Is : List Interval) : Prop := ∀ I ∈ Is, I.Valid
def Separated (Is : List Interval) : Prop := Is.Pairwise (fun I J => I.hi + 1 < J.lo)

def hull (I J : Interval) : Interval := ⟨min I.lo J.lo, max I.hi J.hi⟩

@[simp] theorem contains_nil (x : Int) : ¬Contains [] x := by simp [Contains]
@[simp] theorem contains_cons (I : Interval) (Is : List Interval) (x : Int) :
    Contains (I :: Is) x ↔ I.Contains x ∨ Contains Is x := by
  simp only [Contains, List.mem_cons]
  constructor
  · rintro ⟨J, hJ, hx⟩
    rcases hJ with rfl | hJ
    · exact Or.inl hx
    · exact Or.inr ⟨J, hJ, hx⟩
  · rintro (hx | ⟨J, hJ, hx⟩)
    · exact ⟨I, Or.inl rfl, hx⟩
    · exact ⟨J, Or.inr hJ, hx⟩

theorem hull_valid (I J : Interval) (hI : I.Valid) (hJ : J.Valid) : (hull I J).Valid := by
  dsimp only [Interval.Valid, hull] at *
  omega

theorem contains_hull (I J : Interval) :
    (hI : I.Valid) →
    (hJ : J.Valid) →
    (hIJ : ¬I.hi + 1 < J.lo) →
    (hJI : ¬J.hi + 1 < I.lo) →
    (x : Int) →
    ((hull I J).Contains x ↔ I.Contains x ∨ J.Contains x) := fun _hI _hJ hIJ hJI x => by
  dsimp only [Interval.Contains, Interval.Valid, hull] at *
  omega

def insertInterval (I : Interval) : List Interval → List Interval
  | [] => [I]
  | J :: Js =>
      if I.hi + 1 < J.lo then I :: J :: Js
      else if J.hi + 1 < I.lo then J :: insertInterval I Js
      else insertInterval (hull I J) Js

def normalize : List Interval → List Interval
  | [] => []
  | I :: Is => if I.lo ≤ I.hi then insertInterval I (normalize Is) else normalize Is

theorem contains_insertInterval (I : Interval) (Is : List Interval) (hI : I.Valid)
    (hIs : Valid Is) (x : Int) :
    Contains (insertInterval I Is) x ↔ I.Contains x ∨ Contains Is x := by
  induction Is generalizing I with
  | nil => simp only [insertInterval, contains_cons, contains_nil, or_false]
  | cons J Js ih =>
    have hJ := hIs J (by simp)
    have hJs : Valid Js := fun K hK => hIs K (by simp [hK])
    by_cases hIJ : I.hi + 1 < J.lo
    · simp only [insertInterval, hIJ, if_true, contains_cons]
    · by_cases hJI : J.hi + 1 < I.lo
      · simp only [insertInterval, hIJ, if_false, hJI, if_true, contains_cons,
          ih I hI hJs]
        simp only [or_assoc, or_left_comm, or_comm]
      · simp only [insertInterval, hIJ, if_false, hJI,
          ih (hull I J) (hull_valid I J hI hJ) hJs,
          contains_hull I J hI hJ hIJ hJI, contains_cons]
        simp only [or_assoc]

theorem insertInterval_valid (I : Interval) (Is : List Interval) (hI : I.Valid)
    (hIs : Valid Is) : Valid (insertInterval I Is) := by
  induction Is generalizing I with
  | nil => simpa [insertInterval, Valid] using hI
  | cons J Js ih =>
    have hJ := hIs J (by simp)
    have hJs : Valid Js := fun K hK => hIs K (by simp [hK])
    by_cases hIJ : I.hi + 1 < J.lo
    · simp only [insertInterval, hIJ, if_true]
      intro K hK
      simp only [List.mem_cons] at hK
      rcases hK with rfl | hK
      · exact hI
      · exact hIs K (List.mem_cons.mpr hK)
    · by_cases hJI : J.hi + 1 < I.lo
      · simp only [insertInterval, hIJ, if_false, hJI, if_true]
        intro K hK
        simp only [List.mem_cons] at hK
        rcases hK with rfl | hK
        · exact hJ
        · exact ih I hI hJs K hK
      · simp only [insertInterval, hIJ, if_false, hJI]
        exact ih (hull I J) (hull_valid I J hI hJ) hJs

theorem insertInterval_lower (I : Interval) (Is : List Interval) (a : Int)
    (hI : a < I.lo) (hIs : ∀ J ∈ Is, a < J.lo) :
    ∀ J ∈ insertInterval I Is, a < J.lo := by
  induction Is generalizing I with
  | nil => simpa only [insertInterval, List.mem_singleton, forall_eq] using hI
  | cons J Js ih =>
    have hJ := hIs J (by simp)
    have hJs : ∀ K ∈ Js, a < K.lo := fun K hK => hIs K (by simp [hK])
    by_cases hIJ : I.hi + 1 < J.lo
    · simp only [insertInterval, hIJ, if_true]
      intro K hK
      simp only [List.mem_cons] at hK
      rcases hK with rfl | hK
      · exact hI
      · exact hIs K (List.mem_cons.mpr hK)
    · by_cases hJI : J.hi + 1 < I.lo
      · simp only [insertInterval, hIJ, if_false, hJI, if_true]
        intro K hK
        simp only [List.mem_cons] at hK
        rcases hK with rfl | hK
        · exact hJ
        · exact ih I hI hJs K hK
      · simp only [insertInterval, hIJ, if_false, hJI]
        apply ih (hull I J) ?_ hJs
        dsimp [hull]
        omega

theorem insertInterval_separated (I : Interval) (Is : List Interval)
    (hI : I.Valid) (hIs : Valid Is) (hs : Separated Is) :
    Separated (insertInterval I Is) := by
  induction Is generalizing I with
  | nil => simp [insertInterval, Separated]
  | cons J Js ih =>
    have hJ := hIs J (by simp)
    have hJs : Valid Js := fun K hK => hIs K (by simp [hK])
    have hh := List.pairwise_cons.mp hs
    by_cases hIJ : I.hi + 1 < J.lo
    · simp only [insertInterval, hIJ, if_true]
      apply List.pairwise_cons.mpr
      refine ⟨?_, hs⟩
      intro K hK
      simp only [List.mem_cons] at hK
      rcases hK with rfl | hK
      · exact hIJ
      · have hk := hh.1 K hK
        unfold Interval.Valid at hJ
        omega
    · by_cases hJI : J.hi + 1 < I.lo
      · simp only [insertInterval, hIJ, if_false, hJI, if_true]
        exact List.pairwise_cons.mpr
          ⟨insertInterval_lower I Js (J.hi + 1) hJI hh.1, ih I hI hJs hh.2⟩
      · simp only [insertInterval, hIJ, if_false, hJI]
        exact ih (hull I J) (hull_valid I J hI hJ) hJs hh.2

theorem normalize_valid (Is : List Interval) : Valid (normalize Is) := by
  induction Is with
  | nil => simp [normalize, Valid]
  | cons I Is ih =>
    simp only [normalize]
    split
    · exact insertInterval_valid I _ ‹I.lo ≤ I.hi› ih
    · exact ih

theorem normalize_separated (Is : List Interval) : Separated (normalize Is) := by
  induction Is with
  | nil => simp [normalize, Separated]
  | cons I Is ih =>
    simp only [normalize]
    split
    · exact insertInterval_separated I _ ‹I.lo ≤ I.hi› (normalize_valid Is) ih
    · exact ih

theorem contains_normalize (Is : List Interval) (x : Int) :
    Contains (normalize Is) x ↔ Contains Is x := by
  induction Is with
  | nil => rfl
  | cons I Is ih =>
    by_cases hI : I.lo ≤ I.hi
    · simp only [normalize, hI, if_true,
        contains_insertInterval I _ hI (normalize_valid Is), ih, contains_cons]
    · have hx : ¬I.Contains x := by unfold Interval.Contains; omega
      simp only [normalize, hI, if_false, contains_cons, hx, false_or, ih]

theorem valid_empty_iff (Is : List Interval) (hv : Valid Is) :
    Is = [] ↔ ¬∃ x, Contains Is x := by
  constructor
  · rintro rfl ⟨x, hx⟩
    exact contains_nil x hx
  · intro h
    cases Is with
    | nil => rfl
    | cons I Is =>
      have hI := hv I (by simp)
      exact False.elim (h ⟨I.lo, I, by simp, Int.le_refl _, hI⟩)

theorem normalize_empty_iff (Is : List Interval) :
    normalize Is = [] ↔ ¬∃ x, Contains Is x := by
  rw [valid_empty_iff _ (normalize_valid Is)]
  simp only [contains_normalize]

end P196.PaperIntervalPreimage
