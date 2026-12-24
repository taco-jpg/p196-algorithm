import P196.Periodic.Rec0.ReturnReachability.Trace
import P196.Dynamics.Predecessors.DigitSplitting.NumericFibers

/-! Exact numerical/literal return equivalence for protected rec0 words.
The normalized cap determines phase and canonical digit length determines
raw coefficient length. Fixed-width symmetric injectivity is imported.
The private list adapter follows the verified V3NumericalReturn adapter.
No returning centre, finite protected trajectory, or clock is assumed to exist. -/
namespace P8ReturnReachability
open Agent120.Neutral LatticeBand P8UniversalPump Agent101

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem val_eq_natValue (w : List Nat) :
    val 10 w = natValue w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      have hc : natValue (a :: w) = a + 10 * natValue w := by
        simp [natValue, DecimalDigits.value_shift, digitFn]
        rfl
      rw [hc, ← ih]
      rfl

private theorem raw_eq_of_value_eq
    (a b : List Nat)
    (ha : ∀ v ∈ a, v ≤ 18) (hb : ∀ v ∈ b, v ≤ 18)
    (hlen : a.length = b.length)
    (hsa : a.reverse = a) (hsb : b.reverse = b)
    (hv : val 10 a = val 10 b) :
    a = b := by
  have hnv : natValue a = natValue b := by
    rw [← val_eq_natValue a, ← val_eq_natValue b]
    exact hv
  have heqv :
      DecimalDigits.value (digitFn a) a.length =
        DecimalDigits.value (digitFn b) a.length := by
    simpa only [natValue, ← hlen] using hnv
  have heq := ReverseAddInverse.symmetric_value_injective
    (digitFn a) (digitFn b) a.length
    (bounded_digitFn a 18 ha)
    (by simpa only [hlen] using bounded_digitFn b 18 hb)
    (digitFn_symmetric_of_reverse a hsa)
    (by simpa only [hlen] using digitFn_symmetric_of_reverse b hsb)
    heqv
  apply List.ext_getElem hlen
  intro i hi hj
  simpa only [digitFn_getElem a i hi, digitFn_getElem b i hj]
    using heq i hi

private theorem repeat_bound
    (w : List Nat) (hw : ∀ v ∈ w, v ≤ 18) (n : Nat) :
    ∀ v ∈ rp w n, v ≤ 18 := by
  induction n with
  | zero => simp
  | succ n ih =>
      intro v hv
      simp only [rp_succ, List.mem_append] at hv
      exact hv.elim (hw v) (ih v)

private theorem frame_bound
    (a c : List Nat)
    (ha : ∀ v ∈ a, v ≤ 18) (hc : ∀ v ∈ c, v ≤ 18) :
    ∀ v ∈ P8SharpShield.frame a c, v ≤ 18 := by
  intro v hv
  simp only [P8SharpShield.frame, List.mem_append, List.mem_reverse] at hv
  exact hv.elim (fun h => h.elim (ha v) (hc v)) (ha v)

private theorem template_bound
    (t : Fin 8) (q : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) :
    ∀ v ∈ template t q C, v ≤ 18 := by
  have hrep := repeat_bound (tile t) (tile_bounded t) q
  have hp : ∀ v ∈ cap t ++ rp (tile t) q, v ≤ 18 := by
    intro v hv
    exact (List.mem_append.mp hv).elim (cap_bounded t v) (hrep v)
  have hall := frame_bound (cap t ++ rp (tile t) q) C hp hC
  simpa only [
    template, P8SharpShield.frame, List.reverse_append,
    reverse_rp, List.append_assoc
  ] using hall

private theorem template_symmetric
    (t : Fin 8) (q : Nat) (C : List Nat)
    (hC : C.reverse = C) :
    (template t q C).reverse = template t q C := by
  simp [template, reverse_rp, hC, List.append_assoc]

private theorem lowCap_prefix_two_injective
    (s t : Fin 8)
    (h : (lowCap s).take 2 = (lowCap t).take 2) :
    s = t := by
  have hfinite : ∀ s t : Fin 8,
      (lowCap s).take 2 = (lowCap t).take 2 → s = t := by
    decide +kernel
  exact hfinite s t h

private theorem template_digits_take_two
    (t : Fin 8) (q : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) :
    (digits 10 (val 10 (template t (q + 1) C))).take 2 =
      (lowCap t).take 2 := by
  rw [actual_digits t q C hC]
  simp only [List.append_assoc]
  apply List.take_append_of_le_length
  simp only [lowCap, norm_length, (phase_bounds t).1]
  decide

private theorem template_digits_length
    (t : Fin 8) (q : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) :
    (digits 10 (val 10 (template t (q + 1) C))).length =
      (template t (q + 1) C).length + (marker t).length := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hA, hU, _, _⟩ :=
    finite_phase_identities t
  have hcap : (alignedHighCap t).length = (cap t).length := by
    simpa only [lowCap, norm_length] using hA.symm
  have htile : (alignedHighTile t).length = (tile t).length := by
    simpa only [lowTile, norm_length] using hU.symm
  rw [actual_digits t q C hC]
  simp only [
    template, coreDigits, List.length_append, length_rp,
    List.length_reverse, lowCap, lowTile, norm_length,
    hcap, htile, (phase_bounds t).1, (phase_bounds t).2.1
  ]
  omega

/-- Equal numerical values of protected templates determine phase and raw
length. No symmetry premise is used here; both reserves are positive. -/
theorem template_value_phase_and_length
    (s t : Fin 8) (a b : Nat) (C D : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hD : ∀ v ∈ D, v ≤ 18)
    (hvalue : val 10 (template s (a + 1) C) =
      val 10 (template t (b + 1) D)) :
    s = t ∧ (template s (a + 1) C).length =
      (template t (b + 1) D).length := by
  have hp := congrArg (fun n : Nat => (digits 10 n).take 2) hvalue
  dsimp only at hp
  rw [template_digits_take_two s a C hC,
      template_digits_take_two t b D hD] at hp
  have hphase := lowCap_prefix_two_injective s t hp
  have hlen := congrArg (fun n : Nat => (digits 10 n).length) hvalue
  dsimp only at hlen
  rw [template_digits_length s a C hC,
      template_digits_length t b D hD] at hlen
  have hmarker := congrArg (fun u : Fin 8 => (marker u).length) hphase
  dsimp only at hmarker
  rw [hmarker] at hlen
  exact ⟨hphase, Nat.add_right_cancel hlen⟩

private theorem shielded_reserve_positive
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (q : Nat) (hq : qmin ≤ q) :
    0 < q := by
  obtain ⟨D, _, hzero⟩ :=
    hshield [] (by simp) q hq 0 (Nat.zero_le T)
  have hlen := congrArg List.length hzero
  simp only [
    wordIter, phaseIter, template, List.length_append,
    List.length_nil, length_rp, List.length_reverse,
    (phase_bounds (0 : Fin 8)).1, (phase_bounds (0 : Fin 8)).2.1
  ] at hlen
  omega

/-- Endpoint protection suffices for the numerical/literal equivalence.
The target reserve must be positive. No intermediate protection, phase
closure, clock, endpoint length, or positive-time premise is assumed. -/
theorem protected_numeric_return_iff_raw_return
    (T q0 e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hCsym : C.reverse = C)
    (hterminal : ∃ D : List Nat, (∀ v ∈ D, v ≤ 18) ∧
      wordIter T (template 0 q0 C) = template (phaseIter 0 T) 1 D)
    (htarget : 0 < q0 + e) :
    (orbit 10 (val 10 (template 0 q0 C)) T =
      val 10 (template 0 (q0 + e) C)) ↔
      wordIter T (template 0 q0 C) = template 0 (q0 + e) C := by
  constructor
  · intro hvalue
    obtain ⟨D, hD, hend⟩ := hterminal
    have hwidth : (q0 + e - 1) + 1 = q0 + e := by omega
    have hrawvalue :
        val 10 (wordIter T (template 0 q0 C)) =
          val 10 (template 0 (q0 + e) C) := by
      simpa only [orbit_wordIter] using hvalue
    have hv :
        val 10 (template (phaseIter 0 T) (0 + 1) D) =
          val 10 (template 0 ((q0 + e - 1) + 1) C) := by
      simpa only [hend, hwidth] using hrawvalue
    have hshape := template_value_phase_and_length
      (phaseIter 0 T) 0 0 (q0 + e - 1) D C hD hC hv
    have hlen :
        (wordIter T (template 0 q0 C)).length =
          (template 0 (q0 + e) C).length := by
      rw [hend]
      simpa only [hwidth, Nat.zero_add] using hshape.2
    have hreturned_bound :
        ∀ v ∈ wordIter T (template 0 q0 C), v ≤ 18 := by
      rw [hend]
      exact template_bound (phaseIter 0 T) 1 D hD
    have hreturned_sym :
        (wordIter T (template 0 q0 C)).reverse =
          wordIter T (template 0 q0 C) := by
      cases T with
      | zero => exact template_symmetric 0 q0 C hCsym
      | succ n => exact pairs_reverse _
    exact raw_eq_of_value_eq _ _
      hreturned_bound (template_bound 0 (q0 + e) C hC)
      hlen hreturned_sym (template_symmetric 0 (q0 + e) C hCsym)
      hrawvalue
  · intro hraw
    rw [orbit_wordIter, hraw]

/-- The universal shield supplies terminal protection and positive reserve.
No clock or phase-period premise is added. -/
theorem shielded_numeric_return_iff_raw_return
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18) (hCsym : C.reverse = C)
    (q0 e : Nat) (hq0 : qmin ≤ q0) :
    (orbit 10 (val 10 (template 0 q0 C)) T =
      val 10 (template 0 (q0 + e) C)) ↔
      wordIter T (template 0 q0 C) = template 0 (q0 + e) C := by
  have hqpos := shielded_reserve_positive qmin T hshield q0 hq0
  exact protected_numeric_return_iff_raw_return T q0 e C hC hCsym
    (hshield C hC q0 hq0 T (Nat.le_refl T)) (by omega)

/-- A per-seed finite protected trace and its numerical return supply
the exact clock and a positive ordinary Lychrel seed. -/
theorem trace_numeric_return_certificate
    (q T e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hCsym : C.reverse = C)
    (htrace : TraceShield q T C) (htarget : 0 < q + e)
    (hT : 0 < T)
    (hnum : orbit 10 (val 10 (template 0 q C)) T =
      val 10 (template 0 (q + e) C)) :
    (8 ∣ T ∧ T = 80 * e) ∧
      0 < val 10 (template 0 q C) ∧ Lychrel 10 (val 10 (template 0 q C)) := by
  have hraw := (protected_numeric_return_iff_raw_return T q e C hC hCsym
    (htrace T (Nat.le_refl T)) htarget).mp hnum
  exact ⟨trace_reference_clock q T e C htrace hraw,
    trace_return_lychrel q T e C htrace hraw hT⟩

/-- Restricting a positive-time complete-return search to bounded symmetric
centres and exact numerical endpoints loses no candidate of the chosen length. -/
theorem shielded_return_exists_iff_numeric
    (qmin T : Nat) (hshield : P8SharpShield.RawShield qmin T)
    (q e L : Nat) (hq : qmin ≤ q) (hT : 0 < T) :
    (∃ C : List Nat, C.length = L ∧
      wordIter T (template 0 q C) = template 0 (q + e) C) ↔
    ∃ C : List Nat, C.length = L ∧ (∀ v ∈ C, v ≤ 18) ∧
      C.reverse = C ∧ orbit 10 (val 10 (template 0 q C)) T =
        val 10 (template 0 (q + e) C) := by
  constructor
  · rintro ⟨C, hL, hret⟩
    have hC := raw_return_centre_bounded T q e C hT hret
    have hs := raw_return_centre_symmetric T q e C hT hret
    exact ⟨C, hL, hC, hs,
      (shielded_numeric_return_iff_raw_return qmin T hshield C hC hs q e hq).mpr hret⟩
  · rintro ⟨C, hL, hC, hs, hnum⟩
    exact ⟨C, hL,
      (shielded_numeric_return_iff_raw_return qmin T hshield C hC hs q e hq).mp hnum⟩

#print axioms template_value_phase_and_length
#print axioms protected_numeric_return_iff_raw_return
#print axioms shielded_numeric_return_iff_raw_return
#print axioms trace_numeric_return_certificate
#print axioms shielded_return_exists_iff_numeric
end P8ReturnReachability
