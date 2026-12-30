import P196.RunLengthDynamics.SuffixBudgets.Divisibility

/-! The paper uses integer gains. Positivity gives a lossless bridge to the
natural-number optimizer, including signed charge coefficients. -/

namespace PaperSuffixBudgets

def SignedChargeFeasible : List Int → List Int → Prop
  | [], [] => True
  | a :: as, g :: gs => 0 < g ∧ (a * (g + gs.sum)) % 9 = 0 ∧ SignedChargeFeasible as gs
  | _, _ => False

theorem signed_positive (cs gs : List Int) (h : SignedChargeFeasible cs gs) :
    ∀ g ∈ gs, 0 < g := by
  induction cs generalizing gs with
  | nil => cases gs <;> simp_all [SignedChargeFeasible]
  | cons a as ih =>
      cases gs with
      | nil => exact False.elim h
      | cons g gs =>
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact h.1
          · exact ih gs h.2.2 t ht

theorem toNat_sum (gs : List Int) (h : ∀ g ∈ gs, 0 ≤ g) :
    ((gs.map Int.toNat).sum : Int) = gs.sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, Int.natCast_add]
      rw [Int.toNat_of_nonneg (h g (by simp)), ih (fun t ht => h t (by simp [ht]))]

theorem cast_sum (gs : List Nat) : (gs.map Int.ofNat).sum = (gs.sum : Int) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]; rfl

theorem signed_to_natural (cs gs : List Int) (h : SignedChargeFeasible cs gs) :
    ChargeFeasible cs (gs.map Int.toNat) := by
  induction cs generalizing gs with
  | nil => cases gs <;> simp_all [SignedChargeFeasible, ChargeFeasible]
  | cons a as ih =>
      cases gs with
      | nil => exact False.elim h
      | cons g gs =>
          have hp := h.1
          have ht := signed_positive as gs h.2.2
          have he : ((g.toNat + (gs.map Int.toNat).sum : Nat) : Int) = g + gs.sum := by
            rw [Int.natCast_add, Int.toNat_of_nonneg (by omega),
              toNat_sum gs (fun t hm => by have := ht t hm; omega)]
          refine ⟨by omega, ?_, ih gs h.2.2⟩
          rw [he]
          exact h.2.1

theorem natural_to_signed (cs : List Int) (gs : List Nat) (h : ChargeFeasible cs gs) :
    SignedChargeFeasible cs (gs.map Int.ofNat) := by
  induction cs generalizing gs with
  | nil => cases gs <;> simp_all [SignedChargeFeasible, ChargeFeasible]
  | cons a as ih =>
      cases gs with
      | nil => exact False.elim h
      | cons g gs =>
          have hp := h.1
          refine ⟨Int.ofNat_lt.mpr hp, ?_, ih gs h.2.2⟩
          rw [cast_sum]
          exact h.2.1

/-- No negative or positive integer cases are silently discarded: every
positive integer vector is converted without changing any coordinate. -/
theorem signed_gain_roundtrip (cs gs : List Int) (h : SignedChargeFeasible cs gs) :
    (gs.map Int.toNat).map Int.ofNat = gs := by
  have hp := signed_positive cs gs h
  rw [List.map_map]
  calc
    gs.map (Int.ofNat ∘ Int.toNat) = gs.map id := by
      apply List.map_congr_left
      intro g hg
      exact Int.toNat_of_nonneg (by have := hp g hg; omega)
    _ = gs := List.map_id _

theorem signed_minimum (labels gs : List Int)
    (h : SignedChargeFeasible (bandCharges labels) gs) :
    (optimalTotal (bandModuli labels) : Int) ≤ gs.sum := by
  have hp := signed_positive _ _ h
  have hm := (band_exact_minimum labels).2.2 _ (signed_to_natural _ _ h)
  have hi := Int.ofNat_le.mpr hm
  rw [toNat_sum gs (fun g hg => by have := hp g hg; omega)] at hi
  exact hi

theorem signed_exact_minimum (labels : List Int) :
    SignedChargeFeasible (bandCharges labels)
      ((optimalGains (bandModuli labels)).map Int.ofNat) ∧
      ((optimalGains (bandModuli labels)).map Int.ofNat).sum =
        (optimalTotal (bandModuli labels) : Int) ∧
      ∀ gs, SignedChargeFeasible (bandCharges labels) gs →
        (optimalTotal (bandModuli labels) : Int) ≤ gs.sum := by
  have h := band_exact_minimum labels
  exact ⟨natural_to_signed _ _ h.1, by rw [cast_sum, h.2.1],
    fun gs hg => signed_minimum labels gs hg⟩

end PaperSuffixBudgets

#print axioms PaperSuffixBudgets.signed_to_natural
#print axioms PaperSuffixBudgets.signed_gain_roundtrip
#print axioms PaperSuffixBudgets.signed_exact_minimum
