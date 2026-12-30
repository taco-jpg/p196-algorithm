import P196.SeamPeriod76.PhysicalNormalizationBridge.ProjectedFacts
import P196.SeamPeriod76.Leaf162Checked.Split.Split162

namespace N76PhysicalBridge
open Agent120.Neutral MovingWall N76AssemblyMod11 N76IntervalCertificate
set_option Elab.async false

private theorem member_coefficient (z : Int) (h : 0 ≤ z ∧ z ≤ 18) :
    z ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by
  simp only [List.mem_cons, List.not_mem_nil]
  omega

private theorem member_bit (z : Int) (h : 0 ≤ z ∧ z ≤ 1) :
    z ∈ [0, 1] := by
  simp only [List.mem_cons, List.not_mem_nil]
  omega

theorem physical_leaf162_excluded (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (a503 : coefficientAt Q 27 42 = 5)
    (a4768 : highAt Q 30 41 = 1)
    (a4769 : highAt Q 30 42 = 1) : False := by
  have hd := actual_narrowed_domains Q hQ hE
  exact N76IntervalCertificate.split_leaf_162 (fullVal Q)
    (d376 := hd.d376)
    (d377 := hd.d377)
    (d392 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 392) (by decide)))
    (d393 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 393) (by decide)))
    (d394 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 394) (by decide)))
    (d395 := hd.d395)
    (d411 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 411) (by decide)))
    (d412 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 412) (by decide)))
    (d413 := hd.d413)
    (d448 := hd.d448)
    (d449 := hd.d449)
    (d464 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 464) (by decide)))
    (d465 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 465) (by decide)))
    (d466 := hd.d466)
    (d467 := hd.d467)
    (d482 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 482) (by decide)))
    (d483 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 483) (by decide)))
    (d485 := hd.d485)
    (d500 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 500) (by decide)))
    (d501 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 501) (by decide)))
    (d502 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 502) (by decide)))
    (d503 := hd.d503)
    (d517 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 517) (by decide)))
    (d518 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 518) (by decide)))
    (d519 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 519) (by decide)))
    (d520 := hd.d520)
    (d521 := hd.d521)
    (d536 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 536) (by decide)))
    (d537 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 537) (by decide)))
    (d538 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 538) (by decide)))
    (d539 := hd.d539)
    (d554 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 554) (by decide)))
    (d555 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 555) (by decide)))
    (d556 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 556) (by decide)))
    (d557 := hd.d557)
    (d572 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 572) (by decide)))
    (d573 := member_coefficient _ (fullVal_coefficient_bounds Q hE (j := 573) (by decide)))
    (d592 := hd.d592)
    (d593 := hd.d593)
    (d3611 := member_bit _ (fullVal_carry_bounds Q hE (j := 3611) (by decide)))
    (d3666 := member_bit _ (fullVal_carry_bounds Q hE (j := 3666) (by decide)))
    (d3667 := member_bit _ (fullVal_carry_bounds Q hE (j := 3667) (by decide)))
    (d3718 := member_bit _ (fullVal_carry_bounds Q hE (j := 3718) (by decide)))
    (d3775 := member_bit _ (fullVal_carry_bounds Q hE (j := 3775) (by decide)))
    (d3776 := member_bit _ (fullVal_carry_bounds Q hE (j := 3776) (by decide)))
    (d3887 := member_bit _ (fullVal_carry_bounds Q hE (j := 3887) (by decide)))
    (d4052 := member_bit _ (fullVal_carry_bounds Q hE (j := 4052) (by decide)))
    (d4107 := member_bit _ (fullVal_carry_bounds Q hE (j := 4107) (by decide)))
    (d4108 := member_bit _ (fullVal_carry_bounds Q hE (j := 4108) (by decide)))
    (d4160 := member_bit _ (fullVal_carry_bounds Q hE (j := 4160) (by decide)))
    (d4217 := member_bit _ (fullVal_carry_bounds Q hE (j := 4217) (by decide)))
    (d4218 := member_bit _ (fullVal_carry_bounds Q hE (j := 4218) (by decide)))
    (d4273 := member_bit _ (fullVal_carry_bounds Q hE (j := 4273) (by decide)))
    (d4326 := member_bit _ (fullVal_carry_bounds Q hE (j := 4326) (by decide)))
    (d4327 := member_bit _ (fullVal_carry_bounds Q hE (j := 4327) (by decide)))
    (d4328 := member_bit _ (fullVal_carry_bounds Q hE (j := 4328) (by decide)))
    (d4329 := member_bit _ (fullVal_carry_bounds Q hE (j := 4329) (by decide)))
    (d4380 := member_bit _ (fullVal_carry_bounds Q hE (j := 4380) (by decide)))
    (d4436 := member_bit _ (fullVal_carry_bounds Q hE (j := 4436) (by decide)))
    (d4437 := member_bit _ (fullVal_carry_bounds Q hE (j := 4437) (by decide)))
    (d4438 := member_bit _ (fullVal_carry_bounds Q hE (j := 4438) (by decide)))
    (d4489 := member_bit _ (fullVal_carry_bounds Q hE (j := 4489) (by decide)))
    (d4493 := member_bit _ (fullVal_carry_bounds Q hE (j := 4493) (by decide)))
    (d4545 := member_bit _ (fullVal_carry_bounds Q hE (j := 4545) (by decide)))
    (d4546 := member_bit _ (fullVal_carry_bounds Q hE (j := 4546) (by decide)))
    (d4547 := member_bit _ (fullVal_carry_bounds Q hE (j := 4547) (by decide)))
    (d4548 := member_bit _ (fullVal_carry_bounds Q hE (j := 4548) (by decide)))
    (d4549 := member_bit _ (fullVal_carry_bounds Q hE (j := 4549) (by decide)))
    (d4601 := member_bit _ (fullVal_carry_bounds Q hE (j := 4601) (by decide)))
    (d4657 := member_bit _ (fullVal_carry_bounds Q hE (j := 4657) (by decide)))
    (d4658 := member_bit _ (fullVal_carry_bounds Q hE (j := 4658) (by decide)))
    (d4713 := member_bit _ (fullVal_carry_bounds Q hE (j := 4713) (by decide)))
    (d4714 := member_bit _ (fullVal_carry_bounds Q hE (j := 4714) (by decide)))
    (d4766 := member_bit _ (fullVal_carry_bounds Q hE (j := 4766) (by decide)))
    (d4767 := member_bit _ (fullVal_carry_bounds Q hE (j := 4767) (by decide)))
    (d4768 := member_bit _ (fullVal_carry_bounds Q hE (j := 4768) (by decide)))
    (d4769 := member_bit _ (fullVal_carry_bounds Q hE (j := 4769) (by decide)))
    (d4822 := member_bit _ (fullVal_carry_bounds Q hE (j := 4822) (by decide)))
    (d4879 := member_bit _ (fullVal_carry_bounds Q hE (j := 4879) (by decide)))
    (a503 := by simpa only [fullVal_503] using a503)
    (a4768 := by simpa only [fullVal_4768] using a4768)
    (a4769 := by simpa only [fullVal_4769] using a4769)
    (r3432 := actual_row_3432 Q hQ hE)
    (r3436 := actual_row_3436 Q hQ hE)
    (r3590 := actual_row_3590 Q hQ hE)
    (r3766 := actual_row_3766 Q hQ hE)
    (r4097 := actual_row_4097 Q hQ hE)
    (r4101 := actual_row_4101 Q hQ hE)
    (r4255 := actual_row_4255 Q hQ hE)
    (r4261 := actual_row_4261 Q hQ hE)
    (r4262 := actual_row_4262 Q hQ hE)
    (r4425 := actual_row_4425 Q hQ hE)
    (r4427 := actual_row_4427 Q hQ hE)
    (r4586 := actual_row_4586 Q hQ hE)
    (r4588 := actual_row_4588 Q hQ hE)
    (r4593 := actual_row_4593 Q hQ hE)
    (r4749 := actual_row_4749 Q hQ hE)
    (r4756 := actual_row_4756 Q hQ hE)
    (r4758 := actual_row_4758 Q hQ hE)
    (r4759 := actual_row_4759 Q hQ hE)
    (r4763 := actual_row_4763 Q hQ hE)
    (r4920 := actual_row_4920 Q hQ hE)
    (r4922 := actual_row_4922 Q hQ hE)
    (r4924 := actual_row_4924 Q hQ hE)
    (r5090 := actual_row_5090 Q hQ hE)
    (r5092 := actual_row_5092 Q hQ hE)
    (r5093 := actual_row_5093 Q hQ hE)
    (r5254 := actual_row_5254 Q hQ hE)
    (r13191 := actual_row_13191 Q hQ hE)
    (r16777 := actual_row_16777 Q hQ hE)
    (r16778 := actual_row_16778 Q hQ hE)
    (r16887 := actual_row_16887 Q hQ hE)
    (r16888 := actual_row_16888 Q hQ hE)
    (r16998 := actual_row_16998 Q hQ hE)
    (r17106 := actual_row_17106 Q hQ hE)
    (r17107 := actual_row_17107 Q hQ hE)
    (r17108 := actual_row_17108 Q hQ hE)
    (r17219 := actual_row_17219 Q hQ hE)
    (r17327 := actual_row_17327 Q hQ hE)
    (r17440 := actual_row_17440 Q hQ hE)

theorem physical_leaf162_seam_excluded (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (a503 : (Q 27).getD 17 0 = 5)
    (a4768 : highCarry (edge Q 30) 19 = 1)
    (a4769 : highCarry (edge Q 30) 20 = 1) : False := by
  have h27 : (edge Q 27).J.length = 21 :=
    source_length Q 27 (by decide) (hQ 27 (by decide))
  have h30 : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  apply physical_leaf162_excluded Q hQ hE
  · change (extendedCoeff (edge Q 27) 20 : Int) = 5
    rw [extendedCoeff_eq _ _ (by rw [h27]; decide)]
    have hc := coeff_eq_seam Q hQ 27 42 (by decide) (by decide)
    change coeff (edge Q 27) 20 = (Q 27).getD 17 0 at hc
    rw [hc, a503]
    decide
  · change (extendedHighCarry (edge Q 30) 19 : Int) = 1
    rw [extendedHighCarry_eq (hE 30 (by decide)) _ (by rw [h30]; decide), a4768]
    decide
  · change (extendedHighCarry (edge Q 30) 20 : Int) = 1
    rw [extendedHighCarry_eq (hE 30 (by decide)) _ (by rw [h30]; decide), a4769]
    decide

end N76PhysicalBridge
