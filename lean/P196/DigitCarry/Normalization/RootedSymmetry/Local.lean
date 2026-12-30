import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Base

/-! State-conditioned carry-preserving digit relabelings from Q09.  All carry
states used below are the actual quotient/remainder schoolbook carries. -/
namespace PaperRootedSymmetry
open Agent120.Neutral

structure LocalLift (π : Nat → Nat) (a : Nat → Nat → Nat) : Prop where
  digit_bound : ∀ d, d < 10 → π d < 10
  digit_injective : ∀ d e, d < 10 → e < 10 → π d = π e → d = e
  digit_surjective : ∀ d, d < 10 → ∃ e, e < 10 ∧ π e = d
  coefficient_bound : ∀ c p, c ≤ 1 → p ≤ 18 → a c p ≤ 18
  intertwines : ∀ c p, c ≤ 1 → p ≤ 18 →
    a c p + c = π ((p + c) % 10) + 10 * ((p + c) / 10)

theorem fixes_zero {π a} (h : LocalLift π a) : π 0 = 0 := by
  obtain ⟨e, he, hz⟩ := h.digit_surjective 0 (by decide)
  by_cases he0 : e = 0
  · simpa [he0] using hz
  · have hsum : e - 1 + 1 = e := by omega
    have hmod : e % 10 = e := Nat.mod_eq_of_lt he
    have hdiv : e / 10 = 0 := Nat.div_eq_of_lt he
    have hh := h.intertwines 1 (e - 1) (by decide) (by omega)
    simp only [hsum, hmod, hdiv, hz, Nat.mul_zero, Nat.add_zero] at hh
    omega

theorem fixes_nine {π a} (h : LocalLift π a) : π 9 = 9 := by
  obtain ⟨e, he, hz⟩ := h.digit_surjective 9 (by decide)
  by_cases he9 : e = 9
  · simpa [he9] using hz
  · have hq : 10 + e ≤ 18 := by omega
    have hh := h.intertwines 0 (10 + e) (by decide) hq
    have hb := h.coefficient_bound 0 (10 + e) (by decide) hq
    have hm : (10 + e + 0) % 10 = e := by omega
    have hd : (10 + e + 0) / 10 = 1 := by omega
    rw [hm, hd, hz] at hh
    omega

theorem coefficients_identity {π a} (h : LocalLift π a)
    (hi : ∀ d, d < 10 → π d = d) :
    ∀ c p, c ≤ 1 → p ≤ 18 → a c p = p := by
  intro c p hc hp
  have he := h.intertwines c p hc hp
  rw [hi _ (Nat.mod_lt _ (by decide))] at he
  have hb := Nat.mod_add_div (p + c) 10
  omega

/-- Relabel every input column using its genuine incoming carry. -/
def stateMap (a : Nat → Nat → Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | p :: ps, c => a c p :: stateMap a ps ((p + c) / 10)

@[simp] theorem stateMap_length (a : Nat → Nat → Nat) (P : List Nat) (c : Nat) :
    (stateMap a P c).length = P.length := by
  induction P generalizing c with
  | nil => rfl
  | cons p ps ih => simp only [stateMap, List.length_cons, ih]

theorem stateMap_append (a : Nat → Nat → Nat) (P Q : List Nat) (c : Nat) :
    stateMap a (P ++ Q) c =
      stateMap a P c ++ stateMap a Q (norm 10 P c).2 := by
  induction P generalizing c with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, stateMap, norm, ih]

/-- The transformed coefficients really normalize to the permuted output
digits with exactly the original final carry. -/
theorem norm_stateMap {π a} (h : LocalLift π a) (P : List Nat)
    (hP : ∀ p ∈ P, p ≤ 18) (c : Nat) (hc : c ≤ 1) :
    norm 10 (stateMap a P c) c =
      (((norm 10 P c).1).map π, (norm 10 P c).2) := by
  induction P generalizing c with
  | nil => rfl
  | cons p ps ih =>
    have hp := hP p List.mem_cons_self
    have htail : ∀ q ∈ ps, q ≤ 18 := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    have he := h.intertwines c p hc hp
    have hd := h.digit_bound ((p + c) % 10) (Nat.mod_lt _ (by decide))
    have hm : (a c p + c) % 10 = π ((p + c) % 10) := by omega
    have hv : (a c p + c) / 10 = (p + c) / 10 := by omega
    have hc' : (p + c) / 10 ≤ 1 := by omega
    simp only [stateMap, norm, hm, hv, List.map_cons]
    rw [ih htail _ hc']

theorem stateMap_identity {π a} (h : LocalLift π a)
    (hi : ∀ d, d < 10 → π d = d)
    (P : List Nat) (hP : ∀ p ∈ P, p ≤ 18) (c : Nat) (hc : c ≤ 1) :
    stateMap a P c = P := by
  induction P generalizing c with
  | nil => rfl
  | cons p ps ih =>
    have hp := hP p List.mem_cons_self
    rw [stateMap, coefficients_identity h hi c p hc hp]
    rw [ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)) _ (by omega)]

theorem mirrored_exterior_eq (U V W : List Nat) (hlen : U.length = W.length)
    (hpal : U ++ V ++ W = (U ++ V ++ W).reverse) : U = W.reverse := by
  have hh := congrArg (List.take U.length) hpal
  have hl : (U ++ V ++ W).take U.length = U := by
    rw [List.append_assoc]
    simp [List.take_append_eq_append_take]
  have hr : (U ++ V ++ W).reverse.take U.length = W.reverse := by
    rw [List.reverse_append, List.reverse_append, hlen]
    have he : W.length = W.reverse.length := by simp
    rw [he]
    simp [List.take_append_eq_append_take]
  rwa [hl, hr] at hh

end PaperRootedSymmetry
