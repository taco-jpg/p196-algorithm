import P196.Dynamics.RepunitQuotients.Predecessors.Actual
import P196.Periodic.AffineReturns.AffineRuns.Numeric
import P196.Dynamics.RepunitQuotients.Rigidity.SecondStep

/-! The actual preceding-return length bound in Renewal Section6. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity DecimalDigits DecimalQuantitativeMass Lychrel196 ExactLengthResidues

theorem quotientOrbit_length_bounds (q t : Nat) (hq : 0 < q) :
    decimalLength q ≤ decimalLength (quotientOrbit q t) ∧
      decimalLength (quotientOrbit q t) ≤ decimalLength q + t := by
  induction t with
  | zero => simp [quotientOrbit]
  | succ t ih =>
    have hg := quotientOrbit_growth q t
    have hp : 0 < quotientOrbit q t := by omega
    have hb := quotient_length_growth (quotientOrbit q t) hp
    change decimalLength q ≤ decimalLength (quotientStep (quotientOrbit q t)) ∧
      decimalLength (quotientStep (quotientOrbit q t)) ≤ decimalLength q + (t+1)
    omega

theorem quotientOrbit_length_le (q t : Nat) (hq : 0 < q) :
    decimalLength (quotientOrbit q t) ≤ decimalLength q + t :=
  (quotientOrbit_length_bounds q t hq).2

theorem quotientOrbit_length_mono (q t : Nat) (hq : 0 < q) :
    decimalLength q ≤ decimalLength (quotientOrbit q t) :=
  (quotientOrbit_length_bounds q t hq).1

/-- Exact product width, derived from the canonical complementary digit
blocks. The charge-two guard excludes a leading power-of-ten boundary. -/
theorem guarded_product_length (h q : Nat) (hg : Guarded h q) :
    decimalLength ((10^h-1)*q) = h + decimalLength q := by
  obtain ⟨hm,hmh,hlo,hhi⟩ := guarded_digit_bounds h q hg
  let m := decimalLength q
  let k := h - m
  let d := paddedDigits (10^m-q)
  have hmk : m+k=h := by dsimp [m,k]; omega
  have hd : ∀ i, i < m → d i ≤ 9 := fun i _ => paddedDigits_bound _ i
  have ha : value d m + q = 10^m := by
    rw [paddedDigits_value _ _ (by dsimp [m]; have := hg.1; omega)]
    dsimp [m]
    omega
  have hl := complement_leading_lt_nine d m q hm hd ha hlo
  have hv : value (guardedDigits d m k) (m+k+m) = (10^h-1)*q := by
    rw [guardedDigits_source d m k q hd ha,hmk]
  have hc : Canonical ((10^h-1)*q) (guardedDigits d m k) (m+k+m) :=
    ⟨by omega,guardedDigits_bounded d m k hd,
      guardedDigits_leading d m k hm hl,hv⟩
  have he := decimalLength_of_canonical _ _ _ hc
  simpa only [hmk] using he

/-- The target quotient needs at least k-c digits when its actual
quotient iteration reaches a full-width input after c steps. -/
theorem preceding_return_length_bound_full (h q k Q t c : Nat)
    (hg : Guarded h q) (hQ : Guarded k Q)
    (hreturn : orbit ((10^h-1)*q) t = (10^k-1)*Q)
    (hfull : decimalLength (quotientOrbit Q c) = k) :
    2*(k-h) ≤ t+c := by
  have hsrc := guarded_digit_bounds h q hg
  have hpos : 0 < (10^h-1)*q := Nat.mul_pos (repunit_pos h (by omega)) hg.1
  have hb := (PaperAffineRuns.ordinary_width_bounds ((10^h-1)*q) t hpos).2
  rw [hreturn,guarded_product_length h q hg,guarded_product_length k Q hQ] at hb
  have hc := quotientOrbit_length_le Q c hQ.1
  rw [hfull] at hc
  omega

/-- All premises concern an actual ordinary return, actual guarded
quotient states, and the next exit. No abstract width budget is assumed. -/
theorem preceding_return_length_bound (h q k Q t c : Nat)
    (hg : Guarded h q) (hQ : Guarded k Q)
    (hreturn : orbit ((10^h-1)*q) t = (10^k-1)*Q)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit Q j))
    (hexit : 10^k ≤ quotientStep (quotientOrbit Q c)) :
    2*(k-h) ≤ t+c :=
  preceding_return_length_bound_full h q k Q t c hg hQ hreturn
    (exit_full_width k (quotientOrbit Q c) (hguard c (Nat.le_refl c)) hexit)

theorem preceding_return_followed_by_guarded_run (h q k Q t c : Nat)
    (hg : Guarded h q) (hQ : Guarded k Q)
    (hreturn : orbit ((10^h-1)*q) t = (10^k-1)*Q)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit Q j))
    (hexit : 10^k ≤ quotientStep (quotientOrbit Q c)) :
    2*(k-h) ≤ t+c ∧
      orbit ((10^h-1)*q) (t+c) = (10^k-1)*quotientOrbit Q c := by
  refine ⟨preceding_return_length_bound h q k Q t c hg hQ hreturn hguard hexit,?_⟩
  rw [LychrelCertificates.orbit_add,hreturn]
  exact guarded_orbit_eq k Q c (fun j hj => hguard j (by omega))

#print axioms quotientOrbit_length_le
#print axioms quotientOrbit_length_mono
#print axioms guarded_product_length
#print axioms preceding_return_length_bound
#print axioms preceding_return_followed_by_guarded_run

end PaperX07Predecessors
