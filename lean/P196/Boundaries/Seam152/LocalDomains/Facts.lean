import P196.Boundaries.Seam152.LocalDomains.LocalRows

/-! Reconstruct imported OriginalFacts using a nonclosing window. -/
namespace N152LocalDomains

set_option Elab.async false

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand N76PhysicalBridge

theorem prefix_original_facts (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : WindowAccepted Q) :
    N76NarrowedWitness.OriginalFacts (fullVal Q) where
  coefficients := by
    intro j hj
    have hc : N76NarrowedWitness.coefficientIDs.all
        (fun j => decide (j ∈ unionCoefficientIDs)) = true := by decide
    exact local_coefficient_bounds Q hE
      (of_decide_eq_true (List.all_eq_true.mp hc j hj))
  carries := by
    intro j hj
    have hc : N76NarrowedWitness.carryIDs.all
        (fun j => decide (j ∈ unionCarryIDs)) = true := by decide
    exact local_carry_bounds Q hE
      (of_decide_eq_true (List.all_eq_true.mp hc j hj))
  r3434 := by
    simpa only [fullVal_377, fullVal_3611, fullVal_3612] using Rows.row_3434 Q hQ hE
  r3436 := by
    simpa only [fullVal_376, fullVal_377, fullVal_395, fullVal_3611, fullVal_3612, fullVal_3666, fullVal_3667] using Rows.row_3436 Q hQ hE
  r3437 := by
    simpa only [fullVal_3612, fullVal_3613] using Rows.row_3437 Q hQ hE
  r3438 := by
    simpa only [fullVal_3668, fullVal_3669] using Rows.row_3438 Q hQ hE
  r3439 := by
    simpa only [fullVal_377, fullVal_3612, fullVal_3613, fullVal_3667, fullVal_3668] using Rows.row_3439 Q hQ hE
  r3599 := by
    simpa only [fullVal_395, fullVal_3721, fullVal_3722] using Rows.row_3599 Q hQ hE
  r3600 := by
    simpa only [fullVal_395, fullVal_3777, fullVal_3778] using Rows.row_3600 Q hQ hE
  r3601 := by
    simpa only [fullVal_395, fullVal_413, fullVal_3721, fullVal_3722, fullVal_3777, fullVal_3778] using Rows.row_3601 Q hQ hE
  r3602 := by
    simpa only [fullVal_3722, fullVal_3723] using Rows.row_3602 Q hQ hE
  r3603 := by
    simpa only [fullVal_3778, fullVal_3779] using Rows.row_3603 Q hQ hE
  r3604 := by
    simpa only [fullVal_3722, fullVal_3723, fullVal_3778, fullVal_3779] using Rows.row_3604 Q hQ hE
  r3768 := by
    simpa only [fullVal_3832, fullVal_3833] using Rows.row_3768 Q hQ hE
  r3769 := by
    simpa only [fullVal_3888, fullVal_3889] using Rows.row_3769 Q hQ hE
  r3770 := by
    simpa only [fullVal_413, fullVal_431, fullVal_3832, fullVal_3833, fullVal_3887, fullVal_3888] using Rows.row_3770 Q hQ hE
  r3933 := by
    simpa only [fullVal_431, fullVal_3942, fullVal_3943] using Rows.row_3933 Q hQ hE
  r3934 := by
    simpa only [fullVal_431, fullVal_3998, fullVal_3999] using Rows.row_3934 Q hQ hE
  r3935 := by
    simpa only [fullVal_431, fullVal_449, fullVal_3942, fullVal_3943, fullVal_3998, fullVal_3999] using Rows.row_3935 Q hQ hE
  r3936 := by
    simpa only [fullVal_3943, fullVal_3944] using Rows.row_3936 Q hQ hE
  r3937 := by
    simpa only [fullVal_3999, fullVal_4000] using Rows.row_3937 Q hQ hE
  r3938 := by
    simpa only [fullVal_3943, fullVal_3944, fullVal_3999, fullVal_4000] using Rows.row_3938 Q hQ hE
  r4099 := by
    simpa only [fullVal_449, fullVal_4052, fullVal_4053] using Rows.row_4099 Q hQ hE
  r4101 := by
    simpa only [fullVal_448, fullVal_449, fullVal_467, fullVal_4052, fullVal_4053, fullVal_4107, fullVal_4108] using Rows.row_4101 Q hQ hE
  r4102 := by
    simpa only [fullVal_4053, fullVal_4054] using Rows.row_4102 Q hQ hE
  r4103 := by
    simpa only [fullVal_4109, fullVal_4110] using Rows.row_4103 Q hQ hE
  r4104 := by
    simpa only [fullVal_449, fullVal_4053, fullVal_4054, fullVal_4108, fullVal_4109] using Rows.row_4104 Q hQ hE
  r4263 := by
    simpa only [fullVal_466, fullVal_484, fullVal_4162, fullVal_4163, fullVal_4218, fullVal_4219] using Rows.row_4263 Q hQ hE
  r4264 := by
    simpa only [fullVal_467, fullVal_4163, fullVal_4164] using Rows.row_4264 Q hQ hE
  r4265 := by
    simpa only [fullVal_467, fullVal_4219, fullVal_4220] using Rows.row_4265 Q hQ hE
  r4266 := by
    simpa only [fullVal_467, fullVal_485, fullVal_4163, fullVal_4164, fullVal_4219, fullVal_4220] using Rows.row_4266 Q hQ hE
  r4267 := by
    simpa only [fullVal_4164, fullVal_4165] using Rows.row_4267 Q hQ hE
  r4268 := by
    simpa only [fullVal_4220, fullVal_4221] using Rows.row_4268 Q hQ hE
  r4269 := by
    simpa only [fullVal_4164, fullVal_4165, fullVal_4220, fullVal_4221] using Rows.row_4269 Q hQ hE
  r4430 := by
    simpa only [fullVal_485, fullVal_4273, fullVal_4274] using Rows.row_4430 Q hQ hE
  r4432 := by
    simpa only [fullVal_484, fullVal_485, fullVal_503, fullVal_4273, fullVal_4274, fullVal_4328, fullVal_4329] using Rows.row_4432 Q hQ hE
  r4433 := by
    simpa only [fullVal_4274, fullVal_4275] using Rows.row_4433 Q hQ hE
  r4434 := by
    simpa only [fullVal_4330, fullVal_4331] using Rows.row_4434 Q hQ hE
  r4435 := by
    simpa only [fullVal_485, fullVal_4274, fullVal_4275, fullVal_4329, fullVal_4330] using Rows.row_4435 Q hQ hE
  r4595 := by
    simpa only [fullVal_503, fullVal_4383, fullVal_4384] using Rows.row_4595 Q hQ hE
  r4596 := by
    simpa only [fullVal_503, fullVal_4439, fullVal_4440] using Rows.row_4596 Q hQ hE
  r4597 := by
    simpa only [fullVal_503, fullVal_521, fullVal_4383, fullVal_4384, fullVal_4439, fullVal_4440] using Rows.row_4597 Q hQ hE
  r4598 := by
    simpa only [fullVal_4384, fullVal_4385] using Rows.row_4598 Q hQ hE
  r4599 := by
    simpa only [fullVal_4440, fullVal_4441] using Rows.row_4599 Q hQ hE
  r4600 := by
    simpa only [fullVal_4384, fullVal_4385, fullVal_4440, fullVal_4441] using Rows.row_4600 Q hQ hE
  r4761 := by
    simpa only [fullVal_521, fullVal_4493, fullVal_4494] using Rows.row_4761 Q hQ hE
  r4763 := by
    simpa only [fullVal_520, fullVal_521, fullVal_539, fullVal_4493, fullVal_4494, fullVal_4548, fullVal_4549] using Rows.row_4763 Q hQ hE
  r4764 := by
    simpa only [fullVal_4494, fullVal_4495] using Rows.row_4764 Q hQ hE
  r4765 := by
    simpa only [fullVal_4550, fullVal_4551] using Rows.row_4765 Q hQ hE
  r4766 := by
    simpa only [fullVal_521, fullVal_4494, fullVal_4495, fullVal_4549, fullVal_4550] using Rows.row_4766 Q hQ hE
  r4926 := by
    simpa only [fullVal_539, fullVal_4603, fullVal_4604] using Rows.row_4926 Q hQ hE
  r4927 := by
    simpa only [fullVal_539, fullVal_4659, fullVal_4660] using Rows.row_4927 Q hQ hE
  r4928 := by
    simpa only [fullVal_539, fullVal_557, fullVal_4603, fullVal_4604, fullVal_4659, fullVal_4660] using Rows.row_4928 Q hQ hE
  r4929 := by
    simpa only [fullVal_4604, fullVal_4605] using Rows.row_4929 Q hQ hE
  r4930 := by
    simpa only [fullVal_4660, fullVal_4661] using Rows.row_4930 Q hQ hE
  r4931 := by
    simpa only [fullVal_4604, fullVal_4605, fullVal_4660, fullVal_4661] using Rows.row_4931 Q hQ hE
  r5095 := by
    simpa only [fullVal_4714, fullVal_4715] using Rows.row_5095 Q hQ hE
  r5096 := by
    simpa only [fullVal_4770, fullVal_4771] using Rows.row_5096 Q hQ hE
  r5097 := by
    simpa only [fullVal_557, fullVal_575, fullVal_4714, fullVal_4715, fullVal_4769, fullVal_4770] using Rows.row_5097 Q hQ hE
  r5260 := by
    simpa only [fullVal_575, fullVal_4824, fullVal_4825] using Rows.row_5260 Q hQ hE
  r5261 := by
    simpa only [fullVal_575, fullVal_4880, fullVal_4881] using Rows.row_5261 Q hQ hE
  r5262 := by
    simpa only [fullVal_575, fullVal_593, fullVal_4824, fullVal_4825, fullVal_4880, fullVal_4881] using Rows.row_5262 Q hQ hE
  r5263 := by
    simpa only [fullVal_4825, fullVal_4826] using Rows.row_5263 Q hQ hE
  r5264 := by
    simpa only [fullVal_4881, fullVal_4882] using Rows.row_5264 Q hQ hE
  r5265 := by
    simpa only [fullVal_4825, fullVal_4826, fullVal_4881, fullVal_4882] using Rows.row_5265 Q hQ hE
  r5426 := by
    simpa only [fullVal_593, fullVal_4934, fullVal_4935] using Rows.row_5426 Q hQ hE
  r5428 := by
    simpa only [fullVal_592, fullVal_593, fullVal_611, fullVal_4934, fullVal_4935, fullVal_4989, fullVal_4990] using Rows.row_5428 Q hQ hE
  r5429 := by
    simpa only [fullVal_4935, fullVal_4936] using Rows.row_5429 Q hQ hE
  r5430 := by
    simpa only [fullVal_4991, fullVal_4992] using Rows.row_5430 Q hQ hE
  r5431 := by
    simpa only [fullVal_593, fullVal_4935, fullVal_4936, fullVal_4990, fullVal_4991] using Rows.row_5431 Q hQ hE
  r5591 := by
    simpa only [fullVal_611, fullVal_5045, fullVal_5046] using Rows.row_5591 Q hQ hE
  r5592 := by
    simpa only [fullVal_611, fullVal_5101, fullVal_5102] using Rows.row_5592 Q hQ hE
  r5593 := by
    simpa only [fullVal_611, fullVal_629, fullVal_5045, fullVal_5046, fullVal_5101, fullVal_5102] using Rows.row_5593 Q hQ hE
  r5594 := by
    simpa only [fullVal_5046, fullVal_5047] using Rows.row_5594 Q hQ hE
  r5595 := by
    simpa only [fullVal_5102, fullVal_5103] using Rows.row_5595 Q hQ hE
  r5596 := by
    simpa only [fullVal_5046, fullVal_5047, fullVal_5102, fullVal_5103] using Rows.row_5596 Q hQ hE
  r5757 := by
    simpa only [fullVal_629, fullVal_5155, fullVal_5156] using Rows.row_5757 Q hQ hE
  r5760 := by
    simpa only [fullVal_5156, fullVal_5157] using Rows.row_5760 Q hQ hE
  r5761 := by
    simpa only [fullVal_5212, fullVal_5213] using Rows.row_5761 Q hQ hE
  r5762 := by
    simpa only [fullVal_629, fullVal_5156, fullVal_5157, fullVal_5211, fullVal_5212] using Rows.row_5762 Q hQ hE

theorem prefix_narrowed_domains (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : WindowAccepted Q) :
    N76NarrowedWitness.NarrowedDomains (fullVal Q) :=
  N76NarrowedWitness.narrowed_domains _ (prefix_original_facts Q hQ hE)

theorem prefix_fixed_carries (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : WindowAccepted Q) :
    N76NarrowedWitness.FixedCarries (fullVal Q) :=
  N76NarrowedWitness.fixed_carries _ (prefix_original_facts Q hQ hE)

theorem window_original_facts (Q : Nat → List Nat)
    (hQ : WindowWidth Q) (hE : WindowAccepted Q) :
    N76NarrowedWitness.OriginalFacts (fullVal Q) := by
  have h := prefix_original_facts (completed Q) (completed_width Q hQ)
    (completed_accepted Q hE)
  refine {
    coefficients := ?_
    carries := ?_
    r3434 := h.r3434
    r3436 := h.r3436
    r3437 := h.r3437
    r3438 := h.r3438
    r3439 := h.r3439
    r3599 := h.r3599
    r3600 := h.r3600
    r3601 := h.r3601
    r3602 := h.r3602
    r3603 := h.r3603
    r3604 := h.r3604
    r3768 := h.r3768
    r3769 := h.r3769
    r3770 := h.r3770
    r3933 := h.r3933
    r3934 := h.r3934
    r3935 := h.r3935
    r3936 := h.r3936
    r3937 := h.r3937
    r3938 := h.r3938
    r4099 := h.r4099
    r4101 := h.r4101
    r4102 := h.r4102
    r4103 := h.r4103
    r4104 := h.r4104
    r4263 := h.r4263
    r4264 := h.r4264
    r4265 := h.r4265
    r4266 := h.r4266
    r4267 := h.r4267
    r4268 := h.r4268
    r4269 := h.r4269
    r4430 := h.r4430
    r4432 := h.r4432
    r4433 := h.r4433
    r4434 := h.r4434
    r4435 := h.r4435
    r4595 := h.r4595
    r4596 := h.r4596
    r4597 := h.r4597
    r4598 := h.r4598
    r4599 := h.r4599
    r4600 := h.r4600
    r4761 := h.r4761
    r4763 := h.r4763
    r4764 := h.r4764
    r4765 := h.r4765
    r4766 := h.r4766
    r4926 := h.r4926
    r4927 := h.r4927
    r4928 := h.r4928
    r4929 := h.r4929
    r4930 := h.r4930
    r4931 := h.r4931
    r5095 := h.r5095
    r5096 := h.r5096
    r5097 := h.r5097
    r5260 := h.r5260
    r5261 := h.r5261
    r5262 := h.r5262
    r5263 := h.r5263
    r5264 := h.r5264
    r5265 := h.r5265
    r5426 := h.r5426
    r5428 := h.r5428
    r5429 := h.r5429
    r5430 := h.r5430
    r5431 := h.r5431
    r5591 := h.r5591
    r5592 := h.r5592
    r5593 := h.r5593
    r5594 := h.r5594
    r5595 := h.r5595
    r5596 := h.r5596
    r5757 := h.r5757
    r5760 := h.r5760
    r5761 := h.r5761
    r5762 := h.r5762
  }
  · intro j hj
    have hm : j ∈ unionCoefficientIDs := by
      have hc : N76NarrowedWitness.coefficientIDs.all
          (fun j => decide (j ∈ unionCoefficientIDs)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hc j hj)
    rw [← completed_fullVal Q j (coefficient_subset_union j hm)]
    exact h.coefficients j hj
  · intro j hj
    have hm : j ∈ unionCarryIDs := by
      have hc : N76NarrowedWitness.carryIDs.all
          (fun j => decide (j ∈ unionCarryIDs)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hc j hj)
    rw [← completed_fullVal Q j (carry_subset_union j hm)]
    exact h.carries j hj

theorem window_narrowed_domains (Q : Nat → List Nat)
    (hQ : WindowWidth Q) (hE : WindowAccepted Q) :
    N76NarrowedWitness.NarrowedDomains (fullVal Q) :=
  N76NarrowedWitness.narrowed_domains _ (window_original_facts Q hQ hE)

theorem window_fixed_carries (Q : Nat → List Nat)
    (hQ : WindowWidth Q) (hE : WindowAccepted Q) :
    N76NarrowedWitness.FixedCarries (fullVal Q) :=
  N76NarrowedWitness.fixed_carries _ (window_original_facts Q hQ hE)

end N152LocalDomains

#print axioms N152LocalDomains.window_original_facts
#print axioms N152LocalDomains.window_narrowed_domains
#print axioms N152LocalDomains.window_fixed_carries
