import P196.SeamPeriod76.PhysicalNormalizationBridge.SourceRows
import P196.SeamPeriod76.PhysicalNormalizationBridge.UnionLocations
import P196.SeamPeriod76.PhysicalNormalizationBridge.FixedCarries

namespace N76PhysicalBridge
open Agent120.Neutral MovingWall N76AssemblyMod11
set_option Elab.async false

theorem actual_original_facts (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    N76NarrowedWitness.OriginalFacts (fullVal Q) where
  coefficients := by
    intro j hj
    have hc : N76NarrowedWitness.coefficientIDs.all
        (fun j => decide (j ∈ unionCoefficientIDs)) = true := by decide
    exact fullVal_coefficient_bounds Q hE
      (of_decide_eq_true (List.all_eq_true.mp hc j hj))
  carries := by
    intro j hj
    have hc : N76NarrowedWitness.carryIDs.all
        (fun j => decide (j ∈ unionCarryIDs)) = true := by decide
    exact fullVal_carry_bounds Q hE
      (of_decide_eq_true (List.all_eq_true.mp hc j hj))
  r3434 := by
    simpa only [fullVal_377, fullVal_3611, fullVal_3612] using SourceRows.row_3434 Q hQ hE
  r3436 := by
    simpa only [fullVal_376, fullVal_377, fullVal_395, fullVal_3611, fullVal_3612, fullVal_3666, fullVal_3667] using SourceRows.row_3436 Q hQ hE
  r3437 := by
    simpa only [fullVal_3612, fullVal_3613] using SourceRows.row_3437 Q hQ hE
  r3438 := by
    simpa only [fullVal_3668, fullVal_3669] using SourceRows.row_3438 Q hQ hE
  r3439 := by
    simpa only [fullVal_377, fullVal_3612, fullVal_3613, fullVal_3667, fullVal_3668] using SourceRows.row_3439 Q hQ hE
  r3599 := by
    simpa only [fullVal_395, fullVal_3721, fullVal_3722] using SourceRows.row_3599 Q hQ hE
  r3600 := by
    simpa only [fullVal_395, fullVal_3777, fullVal_3778] using SourceRows.row_3600 Q hQ hE
  r3601 := by
    simpa only [fullVal_395, fullVal_413, fullVal_3721, fullVal_3722, fullVal_3777, fullVal_3778] using SourceRows.row_3601 Q hQ hE
  r3602 := by
    simpa only [fullVal_3722, fullVal_3723] using SourceRows.row_3602 Q hQ hE
  r3603 := by
    simpa only [fullVal_3778, fullVal_3779] using SourceRows.row_3603 Q hQ hE
  r3604 := by
    simpa only [fullVal_3722, fullVal_3723, fullVal_3778, fullVal_3779] using SourceRows.row_3604 Q hQ hE
  r3768 := by
    simpa only [fullVal_3832, fullVal_3833] using SourceRows.row_3768 Q hQ hE
  r3769 := by
    simpa only [fullVal_3888, fullVal_3889] using SourceRows.row_3769 Q hQ hE
  r3770 := by
    simpa only [fullVal_413, fullVal_431, fullVal_3832, fullVal_3833, fullVal_3887, fullVal_3888] using SourceRows.row_3770 Q hQ hE
  r3933 := by
    simpa only [fullVal_431, fullVal_3942, fullVal_3943] using SourceRows.row_3933 Q hQ hE
  r3934 := by
    simpa only [fullVal_431, fullVal_3998, fullVal_3999] using SourceRows.row_3934 Q hQ hE
  r3935 := by
    simpa only [fullVal_431, fullVal_449, fullVal_3942, fullVal_3943, fullVal_3998, fullVal_3999] using SourceRows.row_3935 Q hQ hE
  r3936 := by
    simpa only [fullVal_3943, fullVal_3944] using SourceRows.row_3936 Q hQ hE
  r3937 := by
    simpa only [fullVal_3999, fullVal_4000] using SourceRows.row_3937 Q hQ hE
  r3938 := by
    simpa only [fullVal_3943, fullVal_3944, fullVal_3999, fullVal_4000] using SourceRows.row_3938 Q hQ hE
  r4099 := by
    simpa only [fullVal_449, fullVal_4052, fullVal_4053] using SourceRows.row_4099 Q hQ hE
  r4101 := by
    simpa only [fullVal_448, fullVal_449, fullVal_467, fullVal_4052, fullVal_4053, fullVal_4107, fullVal_4108] using SourceRows.row_4101 Q hQ hE
  r4102 := by
    simpa only [fullVal_4053, fullVal_4054] using SourceRows.row_4102 Q hQ hE
  r4103 := by
    simpa only [fullVal_4109, fullVal_4110] using SourceRows.row_4103 Q hQ hE
  r4104 := by
    simpa only [fullVal_449, fullVal_4053, fullVal_4054, fullVal_4108, fullVal_4109] using SourceRows.row_4104 Q hQ hE
  r4263 := by
    simpa only [fullVal_466, fullVal_484, fullVal_4162, fullVal_4163, fullVal_4218, fullVal_4219] using SourceRows.row_4263 Q hQ hE
  r4264 := by
    simpa only [fullVal_467, fullVal_4163, fullVal_4164] using SourceRows.row_4264 Q hQ hE
  r4265 := by
    simpa only [fullVal_467, fullVal_4219, fullVal_4220] using SourceRows.row_4265 Q hQ hE
  r4266 := by
    simpa only [fullVal_467, fullVal_485, fullVal_4163, fullVal_4164, fullVal_4219, fullVal_4220] using SourceRows.row_4266 Q hQ hE
  r4267 := by
    simpa only [fullVal_4164, fullVal_4165] using SourceRows.row_4267 Q hQ hE
  r4268 := by
    simpa only [fullVal_4220, fullVal_4221] using SourceRows.row_4268 Q hQ hE
  r4269 := by
    simpa only [fullVal_4164, fullVal_4165, fullVal_4220, fullVal_4221] using SourceRows.row_4269 Q hQ hE
  r4430 := by
    simpa only [fullVal_485, fullVal_4273, fullVal_4274] using SourceRows.row_4430 Q hQ hE
  r4432 := by
    simpa only [fullVal_484, fullVal_485, fullVal_503, fullVal_4273, fullVal_4274, fullVal_4328, fullVal_4329] using SourceRows.row_4432 Q hQ hE
  r4433 := by
    simpa only [fullVal_4274, fullVal_4275] using SourceRows.row_4433 Q hQ hE
  r4434 := by
    simpa only [fullVal_4330, fullVal_4331] using SourceRows.row_4434 Q hQ hE
  r4435 := by
    simpa only [fullVal_485, fullVal_4274, fullVal_4275, fullVal_4329, fullVal_4330] using SourceRows.row_4435 Q hQ hE
  r4595 := by
    simpa only [fullVal_503, fullVal_4383, fullVal_4384] using SourceRows.row_4595 Q hQ hE
  r4596 := by
    simpa only [fullVal_503, fullVal_4439, fullVal_4440] using SourceRows.row_4596 Q hQ hE
  r4597 := by
    simpa only [fullVal_503, fullVal_521, fullVal_4383, fullVal_4384, fullVal_4439, fullVal_4440] using SourceRows.row_4597 Q hQ hE
  r4598 := by
    simpa only [fullVal_4384, fullVal_4385] using SourceRows.row_4598 Q hQ hE
  r4599 := by
    simpa only [fullVal_4440, fullVal_4441] using SourceRows.row_4599 Q hQ hE
  r4600 := by
    simpa only [fullVal_4384, fullVal_4385, fullVal_4440, fullVal_4441] using SourceRows.row_4600 Q hQ hE
  r4761 := by
    simpa only [fullVal_521, fullVal_4493, fullVal_4494] using SourceRows.row_4761 Q hQ hE
  r4763 := by
    simpa only [fullVal_520, fullVal_521, fullVal_539, fullVal_4493, fullVal_4494, fullVal_4548, fullVal_4549] using SourceRows.row_4763 Q hQ hE
  r4764 := by
    simpa only [fullVal_4494, fullVal_4495] using SourceRows.row_4764 Q hQ hE
  r4765 := by
    simpa only [fullVal_4550, fullVal_4551] using SourceRows.row_4765 Q hQ hE
  r4766 := by
    simpa only [fullVal_521, fullVal_4494, fullVal_4495, fullVal_4549, fullVal_4550] using SourceRows.row_4766 Q hQ hE
  r4926 := by
    simpa only [fullVal_539, fullVal_4603, fullVal_4604] using SourceRows.row_4926 Q hQ hE
  r4927 := by
    simpa only [fullVal_539, fullVal_4659, fullVal_4660] using SourceRows.row_4927 Q hQ hE
  r4928 := by
    simpa only [fullVal_539, fullVal_557, fullVal_4603, fullVal_4604, fullVal_4659, fullVal_4660] using SourceRows.row_4928 Q hQ hE
  r4929 := by
    simpa only [fullVal_4604, fullVal_4605] using SourceRows.row_4929 Q hQ hE
  r4930 := by
    simpa only [fullVal_4660, fullVal_4661] using SourceRows.row_4930 Q hQ hE
  r4931 := by
    simpa only [fullVal_4604, fullVal_4605, fullVal_4660, fullVal_4661] using SourceRows.row_4931 Q hQ hE
  r5095 := by
    simpa only [fullVal_4714, fullVal_4715] using SourceRows.row_5095 Q hQ hE
  r5096 := by
    simpa only [fullVal_4770, fullVal_4771] using SourceRows.row_5096 Q hQ hE
  r5097 := by
    simpa only [fullVal_557, fullVal_575, fullVal_4714, fullVal_4715, fullVal_4769, fullVal_4770] using SourceRows.row_5097 Q hQ hE
  r5260 := by
    simpa only [fullVal_575, fullVal_4824, fullVal_4825] using SourceRows.row_5260 Q hQ hE
  r5261 := by
    simpa only [fullVal_575, fullVal_4880, fullVal_4881] using SourceRows.row_5261 Q hQ hE
  r5262 := by
    simpa only [fullVal_575, fullVal_593, fullVal_4824, fullVal_4825, fullVal_4880, fullVal_4881] using SourceRows.row_5262 Q hQ hE
  r5263 := by
    simpa only [fullVal_4825, fullVal_4826] using SourceRows.row_5263 Q hQ hE
  r5264 := by
    simpa only [fullVal_4881, fullVal_4882] using SourceRows.row_5264 Q hQ hE
  r5265 := by
    simpa only [fullVal_4825, fullVal_4826, fullVal_4881, fullVal_4882] using SourceRows.row_5265 Q hQ hE
  r5426 := by
    simpa only [fullVal_593, fullVal_4934, fullVal_4935] using SourceRows.row_5426 Q hQ hE
  r5428 := by
    simpa only [fullVal_592, fullVal_593, fullVal_611, fullVal_4934, fullVal_4935, fullVal_4989, fullVal_4990] using SourceRows.row_5428 Q hQ hE
  r5429 := by
    simpa only [fullVal_4935, fullVal_4936] using SourceRows.row_5429 Q hQ hE
  r5430 := by
    simpa only [fullVal_4991, fullVal_4992] using SourceRows.row_5430 Q hQ hE
  r5431 := by
    simpa only [fullVal_593, fullVal_4935, fullVal_4936, fullVal_4990, fullVal_4991] using SourceRows.row_5431 Q hQ hE
  r5591 := by
    simpa only [fullVal_611, fullVal_5045, fullVal_5046] using SourceRows.row_5591 Q hQ hE
  r5592 := by
    simpa only [fullVal_611, fullVal_5101, fullVal_5102] using SourceRows.row_5592 Q hQ hE
  r5593 := by
    simpa only [fullVal_611, fullVal_629, fullVal_5045, fullVal_5046, fullVal_5101, fullVal_5102] using SourceRows.row_5593 Q hQ hE
  r5594 := by
    simpa only [fullVal_5046, fullVal_5047] using SourceRows.row_5594 Q hQ hE
  r5595 := by
    simpa only [fullVal_5102, fullVal_5103] using SourceRows.row_5595 Q hQ hE
  r5596 := by
    simpa only [fullVal_5046, fullVal_5047, fullVal_5102, fullVal_5103] using SourceRows.row_5596 Q hQ hE
  r5757 := by
    simpa only [fullVal_629, fullVal_5155, fullVal_5156] using SourceRows.row_5757 Q hQ hE
  r5760 := by
    simpa only [fullVal_5156, fullVal_5157] using SourceRows.row_5760 Q hQ hE
  r5761 := by
    simpa only [fullVal_5212, fullVal_5213] using SourceRows.row_5761 Q hQ hE
  r5762 := by
    simpa only [fullVal_629, fullVal_5156, fullVal_5157, fullVal_5211, fullVal_5212] using SourceRows.row_5762 Q hQ hE

theorem actual_narrowed_domains (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    N76NarrowedWitness.NarrowedDomains (fullVal Q) :=
  N76NarrowedWitness.narrowed_domains _ (actual_original_facts Q hQ hE)

theorem actual_fixed_carries (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    N76NarrowedWitness.FixedCarries (fullVal Q) :=
  N76NarrowedWitness.fixed_carries _ (actual_original_facts Q hQ hE)

end N76PhysicalBridge
