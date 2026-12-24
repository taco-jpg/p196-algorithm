import P196.Periodic.Rec0.UniversalPump.Algebra
import P196.Periodic.Rec0.UniversalPump.Data

/-! Exact ordinary-decimal semantics of the arbitrary-centre rec0 insertion.
The computed centre carry is retained. Neither a returned centre nor an
infinite safe trajectory is assumed in the one-step theorem. -/
namespace P8UniversalPump
open Agent120.Neutral LatticeBand

def template (t : Fin 8) (q : Nat) (C : List Nat) : List Nat :=
  cap t ++ rp (tile t) q ++ C ++ rp (tile t).reverse q ++ (cap t).reverse

def coreDigits (t : Fin 8) (C : List Nat) : List Nat :=
  lowTile t ++ (norm 10 C (lowCarry t)).1 ++
    (norm 10 (tile t).reverse (norm 10 C (lowCarry t)).2).1 ++ marker t

def nextCore (t : Fin 8) (C : List Nat) : List Nat := pairs (coreDigits t C)

theorem normalization (t : Fin 8) (r : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) :
    norm 10 (template t (r+1) C) 0 =
      (lowCap t ++ rp (lowTile t) (r+1) ++ (norm 10 C (lowCarry t)).1 ++
        (norm 10 (tile t).reverse (norm 10 C (lowCarry t)).2).1 ++
        rp (highTile t) r ++ highCap t, overflow t) := by
  obtain ⟨hc, _, _, hw, hr0, hr1, hrh, _⟩ := finite_phase_identities t
  exact norm_outer_repetitions 10 (by decide) (cap t) (tile t) C
    (lowCap t) (lowTile t) (highTile t) (highCap t)
    (lowCarry t) (highCarry t) (overflow t) r hc hC rfl
    (Prod.ext rfl hw) hr0 hr1 (Prod.ext rfl hrh) rfl

theorem actual_digits (t : Fin 8) (r : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) :
    digits 10 (val 10 (template t (r+1) C)) =
      lowCap t ++ rp (lowTile t) r ++ coreDigits t C ++
        rp (alignedHighTile t) r ++ alignedHighCap t := by
  obtain ⟨_, _, hg, _, _, _, _, hlast, htail, hm, _, _, _, _⟩ :=
    finite_phase_identities t
  have hzlen : (highCap t).length = 39 := by
    simp only [highCap, norm_length, List.length_reverse, (phase_bounds t).1]
  have hn := normalization t r C hC
  have hlast' : overflow t = 0 →
      (lowCap t ++ rp (lowTile t) (r+1) ++ (norm 10 C (lowCarry t)).1 ++
        (norm 10 (tile t).reverse (norm 10 C (lowCarry t)).2).1 ++
        rp (highTile t) r ++ highCap t).getLast? ≠ some 0 := by
    intro hg0
    cases he : (highCap t).getLast? with
    | none =>
        have hh := List.getLast?_eq_none_iff.mp he
        rw [hh] at hzlen
        contradiction
    | some a =>
        simp only [List.getLast?_append, he, Option.some_or]
        simpa only [he] using hlast hg0
  have hd := digits_of_norm 10 (by decide) _ _ _ hn hg hlast'
  have hraw : digits 10 (val 10 (template t (r+1) C)) =
      lowCap t ++ rp (lowTile t) (r+1) ++ (norm 10 C (lowCarry t)).1 ++
        (norm 10 (tile t).reverse (norm 10 C (lowCarry t)).2).1 ++
        rp (highTile t) r ++ (highCap t ++ overflowDigits t) := by
    rw [hd]
    unfold overflowDigits
    split <;> simp_all only [List.append_nil, List.append_assoc]
  rw [hraw, htail, rp_succ']
  have hm' := rp_marker_transport (highTile t) (marker t) (alignedHighTile t) hm r
  simp only [List.append_assoc, coreDigits]
  rw [← List.append_assoc (rp (highTile t) r), hm']
  simp only [List.append_assoc]

/-- The full successor, including the overflow-one shift, for every repetition
count and every bounded finite centre. -/
theorem actual_pair_step (t : Fin 8) (r : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) :
    pairs (digits 10 (val 10 (template t (r+1) C))) =
      template (nextPhase t) r (nextCore t C) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hA, hU, hB, hW⟩ :=
    finite_phase_identities t
  rw [actual_digits t r C hC,
    pairs_outer_repetitions _ _ _ _ _ _ hA hU, hB, hW]
  simp only [template, nextCore, reverse_rp]

theorem coreDigits_bounded (t : Fin 8) (C : List Nat) :
    ∀ v ∈ coreDigits t C, v < 10 := by
  intro v hv
  simp only [coreDigits, List.mem_append] at hv
  rcases hv with ((hv | hv) | hv) | hv
  · exact norm_digit_lt 10 (by decide) (tile t) (lowCarry t) v hv
  · exact norm_digit_lt 10 (by decide) C (lowCarry t) v hv
  · exact norm_digit_lt 10 (by decide) (tile t).reverse _ v hv
  · exact marker_bounded t v hv

theorem nextCore_bounded (t : Fin 8) (C : List Nat)
    (_hC : ∀ v ∈ C, v ≤ 18) : ∀ v ∈ nextCore t C, v ≤ 18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have := coreDigits_bounded t C v hv
    omega
  · intro v hv
    have := coreDigits_bounded t C v (List.mem_reverse.mp hv)
    omega

theorem nextCore_symmetric (t : Fin 8) (C : List Nat) :
    (nextCore t C).reverse = nextCore t C := pairs_reverse _

theorem template_positive (t : Fin 8) (q : Nat) (C : List Nat)
    (_hC : ∀ v ∈ C, v ≤ 18) : 0 < val 10 (template t q C) := by
  have hp := cap_value_positive t
  simp only [template, List.append_assoc]
  rw [val_append]
  omega

/-- The successor's protected odd coefficient forbids a palindrome in the
actual normalized source, at every phase and for every centre. -/
theorem template_safe (t : Fin 8) (r : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) :
    ¬ IsPal 10 (val 10 (template t (r+1) C)) := by
  intro hp
  obtain ⟨v, hv, hodd⟩ := cap_has_odd (nextPhase t)
  have hm : v ∈ pairs (digits 10 (val 10 (template t (r+1) C))) := by
    rw [actual_pair_step t r C hC]
    simp [template, hv]
  unfold IsPal at hp
  unfold pairs at hm
  rw [← hp, List.zipWith_self] at hm
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
  omega

end P8UniversalPump
