import P196.CarryArithmetic.SpatialWeightsMod198.Parity
import P196.CarryArithmetic.SpatialWeightsMod198.Standard

/-! Explicit simultaneous weights modulo198 and reduction to every
divisor. Covariance is proved on the actual cyclic carries, not only on
the finite equation matrix. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges MovingCorridorFlux PaperAffineRuns

theorem charge_weight_congruence (M : Int) (x y : Nat → Int)
    (hxy : ∀ i, Cong M (x i) (y i)) (t : Nat) (P d : Nat → Int) :
    Cong M (charge x t P d) (charge y t P d) := by
  apply Cong.sum
  intro j _
  exact ((hxy (48 * t + j)).mul_left (P j)).add
    ((hxy (384 + 48 * t + j)).mul_left (d j))

theorem covariance_of_weight_congruence (M : Int) (x y : Nat → Int)
    (hxy : ∀ i, Cong M (x i) (y i)) (hy : ActualCovariance M y) : ActualCovariance M x := by
  intro tag hv a d ha hd e he
  have hn := charge_weight_congruence M x y hxy (nextPhase tag)
    (actualStep (clock tag) (input tag) a d) e
  have ho := (charge_weight_congruence M x y hxy (phase tag) (input tag) d).mul_left (multiplier tag)
  exact (hn.trans (hy tag hv a d ha hd e he)).trans ho.symm

theorem divisor198_iff (z : Int) : (198 : Int) ∣ z ↔ (2 : Int) ∣ z ∧ (99 : Int) ∣ z := by
  constructor
  · intro h
    exact ⟨Int.dvd_trans (by decide) h, Int.dvd_trans (by decide) h⟩
  · rintro ⟨h2, k, rfl⟩
    have hm := Int.emod_eq_zero_of_dvd h2
    have hk : k % 2 = 0 := by omega
    have he := Int.emod_add_ediv k 2
    refine ⟨k / 2, ?_⟩
    omega

theorem congruence198_iff (a b : Int) : Cong 198 a b ↔ Cong 2 a b ∧ Cong 99 a b :=
  divisor198_iff (a - b)

def weights198 (i : Nat) : Int := (100 * standardWeights i + 99 * parityWeights i) % 198

theorem weights198_normalized : weights198 0 = 1 := by decide

theorem weights198_mod2 (i : Nat) : Cong 2 (weights198 i) (parityWeights i) := by
  have hh := congruence_reduce (by decide : (2 : Int) ∣ 198)
    (cong_mod 198 (100 * standardWeights i + 99 * parityWeights i))
  apply hh.trans
  unfold Cong
  refine ⟨50 * standardWeights i + 49 * parityWeights i, ?_⟩
  omega

theorem weights198_mod99 (i : Nat) : Cong 99 (weights198 i) (standardWeights i) := by
  have hh := congruence_reduce (by decide : (99 : Int) ∣ 198)
    (cong_mod 198 (100 * standardWeights i + 99 * parityWeights i))
  apply hh.trans
  unfold Cong
  refine ⟨standardWeights i + parityWeights i, ?_⟩
  omega

theorem weights198_actual_covariance : ActualCovariance 198 weights198 := by
  have h2 := covariance_of_weight_congruence 2 weights198 parityWeights
    weights198_mod2 parity_actual_covariance
  have h99 := covariance_of_weight_congruence 99 weights198 standardWeights
    weights198_mod99 standard_actual_covariance
  intro tag hv a d ha hd e he
  apply (congruence198_iff _ _).mpr
  exact ⟨h2 tag hv a d ha hd e he, h99 tag hv a d ha hd e he⟩

theorem feasible_of_divisor (M : Nat) (hM : M ∣ 198) : Feasible M := by
  refine ⟨weights198, weights198_normalized, ?_⟩
  have hc : (M : Int) ∣ 198 := Int.ofNat_dvd.mpr hM
  intro tag hv a d ha hd e he
  exact congruence_reduce hc (weights198_actual_covariance tag hv a d ha hd e he)

end PaperSpatialWeightsMod198
