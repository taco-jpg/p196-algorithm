import P196.K1Finite.ParityFlipRows

/-!
Complete coefficient-row classification at the arithmetic centre displacement.
The even-overflow branch reuses the original all-advance exclusions; the odd
branch reuses the new original-table classifications. These are statements
about the stored coefficient rows, not physical-centre or carry realizations.
Source is pending strict compilation, replay, and endpoint axiom audit.
-/

namespace K1Twist

/-- Difference of the two integer ceiling-half coordinates, for every length
and nonnegative growth, including both starting parities. -/
theorem centre_displacement_eq (n g : Nat) :
    (n + g + 1) / 2 - (n + 1) / 2 = (g + 1 - n % 2) / 2 := by
  omega

/-- At even growth, both starting parities give the original half-growth shift. -/
theorem even_centre_shift (g e : Nat) (hg : g % 2 = 0) (he : e ≤ 1) :
    (g + 1 - e) / 2 = g / 2 := by
  omega

/-- Reuse an original even-overflow exclusion to remove the parity conjunct
from the mismatch equation. The supplied exclusion needs only bounded phases. -/
theorem mis_zero_iff_oddComplement_of_even_excluded (L : Lat) (hp : 0 < L.p)
    (heven : ∀ t, t < L.p → ∀ d, 1 ≤ d → L.G t d % 2 = 0 →
      1 ≤ L.mis t d (L.G t d / 2))
    (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    L.mis t d ((L.G t d + 1 - e) / 2) = 0 ↔ OddComplement L t d e := by
  constructor
  · intro hz
    have hodd : L.G t d % 2 = 1 := by
      by_cases hg : L.G t d % 2 = 0
      · have hbound : 1 ≤ L.mis t d (L.G t d / 2) := by
          have h := heven (t % L.p) (Nat.mod_lt _ hp) d hd
            (by simpa only [G_mod] using hg)
          simpa only [G_mod, mis_start_mod] using h
        have hshift := even_centre_shift (L.G t d) e hg he
        rw [hshift] at hz
        omega
      · omega
    exact ⟨hodd, hz⟩
  · intro h
    exact h.2

/-- Exact bridge at the difference of actual arithmetic half-ceiling
coordinates. No odd-growth premise is imposed on the input row equation. -/
theorem pointwise_centre_iff_oddComplement (L : Lat) (hp : 0 < L.p)
    (hm : 0 < L.m) (hW : L.W.length = L.p)
    (hrows : ∀ r ∈ L.W, r.length = L.m)
    (heven : ∀ t, t < L.p → ∀ d, 1 ≤ d → L.G t d % 2 = 0 →
      1 ≤ L.mis t d (L.G t d / 2))
    (n t d : Nat) (hd : 1 ≤ d) :
    (∀ j, j < L.m →
      (L.row (t + d)).getD
          ((j + ((n + L.G t d + 1) / 2 - (n + 1) / 2)) % L.m) 0 +
        (L.row t).getD j 0 = 18) ↔
      OddComplement L t d (n % 2) := by
  have hsource := row_length_of_shape L hp hW hrows t
  have htarget := row_length_of_shape L hp hW hrows (t + d)
  calc
    (∀ j, j < L.m →
      (L.row (t + d)).getD
          ((j + ((n + L.G t d + 1) / 2 - (n + 1) / 2)) % L.m) 0 +
        (L.row t).getD j 0 = 18) ↔
        L.mis t d ((n + L.G t d + 1) / 2 - (n + 1) / 2) = 0 :=
      (mis_zero_iff_pointwise L t d _ hm hsource htarget).symm
    _ ↔ L.mis t d ((L.G t d + 1 - n % 2) / 2) = 0 := by
      rw [centre_displacement_eq]
    _ ↔ OddComplement L t d (n % 2) :=
      mis_zero_iff_oddComplement_of_even_excluded L hp heven t d (n % 2)
        hd (by omega)

/-- rec0: all lengths, starting phases, and positive advances, without an
odd-growth assumption. This is the complete coefficient-row classification. -/
theorem rec0_centre_complement_all_d_iff (n t d : Nat) (hd : 1 ≤ d) :
    (∀ j, j < lat_rec0.m →
      (lat_rec0.row (t + d)).getD
          ((j + ((n + lat_rec0.G t d + 1) / 2 - (n + 1) / 2)) % lat_rec0.m) 0 +
        (lat_rec0.row t).getD j 0 = 18) ↔
      (n % 2 = 0 ∧ d % 80 = 18) ∨ (n % 2 = 1 ∧ d % 80 = 62) := by
  rw [pointwise_centre_iff_oddComplement lat_rec0 (by decide) (by decide)
    rec0_shape.2.2.1 rec0_shape.2.2.2.1 rec0_no_complement_all_d n t d hd]
  exact rec0_oddComplement_all_d_iff t d (n % 2) hd (by omega)

/-- The corresponding complete coefficient-row classification for rec1. -/
theorem rec1_centre_complement_all_d_iff (n t d : Nat) (hd : 1 ≤ d) :
    (∀ j, j < lat_rec1.m →
      (lat_rec1.row (t + d)).getD
          ((j + ((n + lat_rec1.G t d + 1) / 2 - (n + 1) / 2)) % lat_rec1.m) 0 +
        (lat_rec1.row t).getD j 0 = 18) ↔
      (n % 2 = 0 ∧ d % 80 = 18) ∨ (n % 2 = 1 ∧ d % 80 = 62) := by
  rw [pointwise_centre_iff_oddComplement lat_rec1 (by decide) (by decide)
    rec1_shape.2.2.1 rec1_shape.2.2.2.1 rec1_no_complement_all_d n t d hd]
  exact rec1_oddComplement_all_d_iff t d (n % 2) hd (by omega)

/-- rec2 admits no positive coefficient-complement alignment at this
arithmetic displacement, for either starting length parity. -/
theorem rec2_no_centre_complement_all_d (n t d : Nat) (hd : 1 ≤ d) :
    ¬ (∀ j, j < lat_rec2.m →
      (lat_rec2.row (t + d)).getD
          ((j + ((n + lat_rec2.G t d + 1) / 2 - (n + 1) / 2)) % lat_rec2.m) 0 +
        (lat_rec2.row t).getD j 0 = 18) := by
  intro h
  exact rec2_no_oddComplement_all_d t d (n % 2) hd (by omega)
    ((pointwise_centre_iff_oddComplement lat_rec2 (by decide) (by decide)
      rec2_shape.2.2.1 rec2_shape.2.2.2.1 rec2_no_complement_all_d n t d hd).mp h)

/-- The same all-parity exclusion for the original p12/m9 coefficient rows. -/
theorem p12m9_no_centre_complement_all_d (n t d : Nat) (hd : 1 ≤ d) :
    ¬ (∀ j, j < lat_p12m9.m →
      (lat_p12m9.row (t + d)).getD
          ((j + ((n + lat_p12m9.G t d + 1) / 2 - (n + 1) / 2)) % lat_p12m9.m) 0 +
        (lat_p12m9.row t).getD j 0 = 18) := by
  intro h
  exact p12m9_no_oddComplement_all_d t d (n % 2) hd (by omega)
    ((pointwise_centre_iff_oddComplement lat_p12m9 (by decide) (by decide)
      p12m9_shape.2.2.1 p12m9_shape.2.2.2.1 p12m9_no_complement_all_d
      n t d hd).mp h)

private theorem two_stage_from_classification (L : Lat)
    (hclass : ∀ t d e, 1 ≤ d → e ≤ 1 →
      (OddComplement L t d e ↔
        (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62)))
    (n t a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfirst : OddComplement L t a (n % 2))
    (hsecond : OddComplement L (t + a) b ((n + L.G t a) % 2)) :
    (a + b) % 80 = 0 ∧ 80 ≤ a + b := by
  have hf := (hclass t a (n % 2) ha (by omega)).mp hfirst
  have hs := (hclass (t + a) b ((n + L.G t a) % 2) hb (by omega)).mp hsecond
  have hg := hfirst.1
  have hsum : a % 80 + b % 80 = 80 := by omega
  have hmod : (a + b) % 80 = 0 := by
    calc
      (a + b) % 80 = (a % 80 + b % 80) % 80 := Nat.add_mod a b 80
      _ = 0 := by rw [hsum]
  exact ⟨hmod, by omega⟩

/-- Two successive rec0 coefficient complements preserve the second starting
phase and its updated length; their total positive clock is at least 80. -/
theorem rec0_centre_two_stage_lower_bound (n t a b : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfirst : ∀ j, j < lat_rec0.m →
      (lat_rec0.row (t + a)).getD
          ((j + ((n + lat_rec0.G t a + 1) / 2 - (n + 1) / 2)) % lat_rec0.m) 0 +
        (lat_rec0.row t).getD j 0 = 18)
    (hsecond : ∀ j, j < lat_rec0.m →
      (lat_rec0.row (t + a + b)).getD
          ((j + ((n + lat_rec0.G t a + lat_rec0.G (t + a) b + 1) / 2 -
            (n + lat_rec0.G t a + 1) / 2)) % lat_rec0.m) 0 +
        (lat_rec0.row (t + a)).getD j 0 = 18) :
    (a + b) % 80 = 0 ∧ 80 ≤ a + b := by
  have hf := (pointwise_centre_iff_oddComplement lat_rec0 (by decide) (by decide)
    rec0_shape.2.2.1 rec0_shape.2.2.2.1 rec0_no_complement_all_d n t a ha).mp hfirst
  have hs := (pointwise_centre_iff_oddComplement lat_rec0 (by decide) (by decide)
    rec0_shape.2.2.1 rec0_shape.2.2.2.1 rec0_no_complement_all_d
    (n + lat_rec0.G t a) (t + a) b hb).mp hsecond
  exact two_stage_from_classification lat_rec0 rec0_oddComplement_all_d_iff
    n t a b ha hb hf hs

/-- The same coherent two-stage lower bound for the original rec1 rows. -/
theorem rec1_centre_two_stage_lower_bound (n t a b : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfirst : ∀ j, j < lat_rec1.m →
      (lat_rec1.row (t + a)).getD
          ((j + ((n + lat_rec1.G t a + 1) / 2 - (n + 1) / 2)) % lat_rec1.m) 0 +
        (lat_rec1.row t).getD j 0 = 18)
    (hsecond : ∀ j, j < lat_rec1.m →
      (lat_rec1.row (t + a + b)).getD
          ((j + ((n + lat_rec1.G t a + lat_rec1.G (t + a) b + 1) / 2 -
            (n + lat_rec1.G t a + 1) / 2)) % lat_rec1.m) 0 +
        (lat_rec1.row (t + a)).getD j 0 = 18) :
    (a + b) % 80 = 0 ∧ 80 ≤ a + b := by
  have hf := (pointwise_centre_iff_oddComplement lat_rec1 (by decide) (by decide)
    rec1_shape.2.2.1 rec1_shape.2.2.2.1 rec1_no_complement_all_d n t a ha).mp hfirst
  have hs := (pointwise_centre_iff_oddComplement lat_rec1 (by decide) (by decide)
    rec1_shape.2.2.1 rec1_shape.2.2.2.1 rec1_no_complement_all_d
    (n + lat_rec1.G t a) (t + a) b hb).mp hsecond
  exact two_stage_from_classification lat_rec1 rec1_oddComplement_all_d_iff
    n t a b ha hb hf hs

end K1Twist

#print axioms K1Twist.centre_displacement_eq
#print axioms K1Twist.even_centre_shift
#print axioms K1Twist.mis_zero_iff_oddComplement_of_even_excluded
#print axioms K1Twist.pointwise_centre_iff_oddComplement
#print axioms K1Twist.rec0_centre_complement_all_d_iff
#print axioms K1Twist.rec1_centre_complement_all_d_iff
#print axioms K1Twist.rec2_no_centre_complement_all_d
#print axioms K1Twist.p12m9_no_centre_complement_all_d
#print axioms K1Twist.rec0_centre_two_stage_lower_bound
#print axioms K1Twist.rec1_centre_two_stage_lower_bound
