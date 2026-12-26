import P196.Agent2SaturatedProfile.Agent2SaturatedProfile

/-!
# Safety of a genuine saturated return on the ordinary 196 orbit

The existing Agent2 saturated-profile classification is reused exactly.
Canonical witnesses at actual times k and k+P, a returned three-column
prefix, and the exact width gain force every intermediate genuine prefix
and its four constrained inner carries. Each such prefix excludes both
forms of a palindrome predecessor, so every time k+t with 0<t<=P is safe.

This is a finite actual-orbit segment theorem. It does not assert that 196
has such a return, that further returns exist, or that a returned prefix
determines complete periodic caps. No new classification is claimed.
-/

namespace P196.Actual196SaturatedReturnProfile

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent4.Saturation P196.Agent4.WholeWord
open Agent215.Saturated8
open Agent2.SaturatedProfile


private theorem prefix3_congr (q r : Nat → Nat) (L : Nat)
    (hL : 3 ≤ L) (h : ∀ i, i < L → q i = r i) :
    prefix3 q = prefix3 r := by
  unfold prefix3
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]

private theorem canonical_columns_unique (n : Nat) (d e : Nat → Nat)
    (L W : Nat) (hd : Canonical n d L) (he : Canonical n e W) :
    L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i := by
  have hl := DecimalQuantitativeMass.decimalLength_of_canonical n d L hd
  have hw := DecimalQuantitativeMass.decimalLength_of_canonical n e W he
  have hLW : L = W := hl.symm.trans hw
  refine ⟨hLW, ?_⟩
  subst W
  have hvalue : value d L = value e L :=
    hd.2.2.2.trans he.2.2.2.symm
  have hdigits := value_injective d e L hd.2.1 he.2.1 hvalue
  intro i hi
  simp only [columnSum, reflected]
  rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]

/-- Canonical witnesses at the two actual times k and k+P determine the
same eight-state profile at every intermediate actual time. No freely
chosen surrogate carry word enters this statement. -/
theorem ordinary196_saturated_return_profile
    (k P L W : Nat) (d z : Nat → Nat)
    (hd : Canonical (Lychrel196.orbit 196 k) d L)
    (hz : Canonical (Lychrel196.orbit 196 (k + P)) z W)
    (hL : 3 ≤ L)
    (hreturn : prefix3 (columnSum z W) = prefix3 (columnSum d L))
    (hwidth : 2 * W = 2 * L + P) :
    ∃ r : Fin 8, ∀ i, i < P → ∃ f V,
      Canonical (Lychrel196.orbit 196 (k + i)) f V ∧
      3 ≤ V ∧
      prefix3 (columnSum f V) = cycleState (r.val + i) ∧
      ((i + r.val) % 8 = 0 → carry (columnSum f V) (V - 3) = 1) ∧
      ((i + r.val) % 8 = 2 → carry (columnSum f V) (V - 3) = 0) ∧
      ((i + r.val) % 8 = 4 → carry (columnSum f V) (V - 3) = 0) ∧
      ((i + r.val) % 8 = 6 → carry (columnSum f V) (V - 3) = 1) := by
  let q := columnSum d L
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible _ d L hd
  obtain ⟨f, hf, hfr⟩ := iterPairs_representation
    (Lychrel196.orbit 196 k) d q L P hd (fun _ _ => rfl)
  have hfActual : Canonical (Lychrel196.orbit 196 (k + P))
      f (iterPairs q L P).1 := by
    simpa only [LychrelCertificates.orbit_add] using hf
  have hcanonical := canonical_columns_unique
    (Lychrel196.orbit 196 (k + P)) f z (iterPairs q L P).1 W hfActual hz
  have hEndWidth : 3 ≤ (iterPairs q L P).1 := by
    have hw := iterPairs_width_ge q L P
    omega
  have hEndPrefix :
      prefix3 (iterPairs q L P).2 = prefix3 (columnSum z W) :=
    (prefix3_congr _ _ _ hEndWidth hfr).symm.trans
      (prefix3_congr _ _ _ hEndWidth hcanonical.2)
  have hActualReturn : prefix3 (iterPairs q L P).2 = prefix3 q :=
    hEndPrefix.trans hreturn
  have hActualWidth : 2 * (iterPairs q L P).1 = 2 * L + P := by
    rw [hcanonical.1]
    exact hwidth
  obtain ⟨r, hp, h0, h2, h4, h6⟩ :=
    Agent2.SaturatedProfile.actualSaturatedEightCycleTarget q L P ha hL hActualReturn hActualWidth
  refine ⟨r, ?_⟩
  intro i hi
  obtain ⟨a, hac, har⟩ := iterPairs_representation
    (Lychrel196.orbit 196 k) d q L i hd (fun _ _ => rfl)
  have hWi : 3 ≤ (iterPairs q L i).1 := by
    have hw := iterPairs_width_ge q L i
    omega
  have hcActual : Canonical (Lychrel196.orbit 196 (k + i))
      a (iterPairs q L i).1 := by
    simpa only [LychrelCertificates.orbit_add] using hac
  have hcarry := carry_congr_upto (columnSum a (iterPairs q L i).1)
    (iterPairs q L i).2 (iterPairs q L i).1 har
    ((iterPairs q L i).1 - 3) (by omega)
  refine ⟨a, (iterPairs q L i).1, hcActual, hWi,
    (prefix3_congr _ _ _ hWi har).trans (hp i hi), ?_, ?_, ?_, ?_⟩
  · intro hphase
    exact hcarry.trans (h0 i hi hphase)
  · intro hphase
    exact hcarry.trans (h2 i hi hphase)
  · intro hphase
    exact hcarry.trans (h4 i hi hphase)
  · intro hphase
    exact hcarry.trans (h6 i hi hphase)

private theorem cycle_state_safe :
    ∀ r : Fin 8,
      (cycleState r.val).a ≠ 11 ∧
      (9 < (cycleState r.val).a ∨ 9 < (cycleState r.val).b) := by
  decide

private theorem skeleton_step_nonpalindrome
    (n L r : Nat) (d : Nat → Nat)
    (hd : Canonical n d L) (hL : 3 ≤ L)
    (hp : prefix3 (columnSum d L) = cycleState r) :
    ¬ Lychrel196.Palindrome (Lychrel196.step n) := by
  have hsafe := cycle_state_safe ⟨r % 8, Nat.mod_lt _ (by decide)⟩
  have hsafe' :
      (cycleState r).a ≠ 11 ∧
      (9 < (cycleState r).a ∨ 9 < (cycleState r).b) := by
    simpa only [cycleState_mod] using hsafe
  have h0 : columnSum d L 0 = (cycleState r).a := congrArg Prefix.a hp
  have h1 : columnSum d L 1 = (cycleState r).b := congrArg Prefix.b hp
  intro hpal
  have hv : Lychrel196.Palindrome (Lychrel196.step (value d L)) := by
    rw [hd.2.2.2]
    exact hpal
  rcases (step_palindrome_iff d L hd.1 hd.2.1 hd.2.2.1).mp hv with hlo | h11
  · have hlo0 := hlo 0 (by omega)
    have hlo1 := hlo 1 (by omega)
    rcases hsafe'.2 with ha | hb <;> omega
  · exact hsafe'.1 (h0.symm.trans h11.1)

/-- A genuine saturated return makes every following step through the
return endpoint nonpalindromic. The start time itself is deliberately
excluded: the hypotheses concern its forward block. -/
theorem ordinary196_saturated_return_segment_safe
    (k P L W : Nat) (d z : Nat → Nat)
    (hd : Canonical (Lychrel196.orbit 196 k) d L)
    (hz : Canonical (Lychrel196.orbit 196 (k + P)) z W)
    (hL : 3 ≤ L)
    (hreturn : prefix3 (columnSum z W) = prefix3 (columnSum d L))
    (hwidth : 2 * W = 2 * L + P) :
    ∀ t, 0 < t → t ≤ P →
      ¬ Lychrel196.Palindrome (Lychrel196.orbit 196 (k + t)) := by
  obtain ⟨r, hr⟩ := ordinary196_saturated_return_profile k P L W d z
    hd hz hL hreturn hwidth
  intro t ht hP
  obtain ⟨f, V, hcan, hV, hp, _⟩ := hr (t - 1) (by omega)
  have hn := skeleton_step_nonpalindrome
    (Lychrel196.orbit 196 (k + (t - 1))) V (r.val + (t - 1))
    f hcan hV hp
  have htime : k + t = (k + (t - 1)) + 1 := by omega
  rw [htime]
  exact hn

#print axioms ordinary196_saturated_return_profile
#print axioms ordinary196_saturated_return_segment_safe

end P196.Actual196SaturatedReturnProfile
