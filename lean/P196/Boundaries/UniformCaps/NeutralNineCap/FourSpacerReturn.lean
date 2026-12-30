import P196.Boundaries.UniformCaps.NeutralNineCap.SparsePrefixCharge
import P196.Boundaries.UniformCaps.NeutralNineCap.AutomaticWidth
import P196.Boundaries.UniformCaps.NeutralNineCap.CompatibleRightRootThird

/-!
A necessary reduction for the proposed four-defect RIGHT root
4 :: replicate m 9 ++ [d,u,4]. The existing modulo-eleven charge and
original compatible suffix theorem are reused. Spacer length remains
arbitrary, every actual root 0/76/152 is independent, and the compatible
endpoint retains the same actual LEFT carry. No return is constructed.
-/
namespace NeutralNineCap.FourSpacerReturn

open Agent2Exterior PaperMod11 NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Exact alternating charge of the proposed spacer root. -/
theorem four_spacer_charge (m d u : Nat) :
    alternatingSum (4 :: (List.replicate m 9 ++ [d,u,4])) =
      if m % 2 = 0 then (u : Int) - d else (d : Int) - u - 1 := by
  simp only [alternatingSum, alternatingSum_append, neutral_prefix_charge,
    List.length_replicate]
  by_cases hm : m % 2 = 0
  · simp only [paritySign_mod, hm, ite_true, Int.one_mul, Int.sub_zero]
    omega
  · simp only [paritySign_mod, hm, ite_false, Int.neg_mul,
      Int.one_mul, Int.sub_zero]
    omega

/-- The original root residue and admitted suffix coefficients leave
exactly these four necessary choices and forbid every even spacer. -/
theorem four_spacer_charge_options (m d u : Nat)
    (hu : u = 1 ∨ u = 10)
    (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 10 ∨ d = 12 ∨ d = 14)
    (hc : alternatingSum (4 :: (List.replicate m 9 ++ [d,u,4])) % 11 =
      if (m + 4) % 2 = 0 then 8 else 1) :
    m % 2 = 1 ∧
      ((d = 1 ∧ u = 10) ∨ (d = 3 ∧ u = 1) ∨
       (d = 12 ∧ u = 10) ∨ (d = 14 ∧ u = 1)) := by
  rw [four_spacer_charge] at hc
  by_cases hm : m % 2 = 0
  · have hp : (m + 4) % 2 = 0 := by omega
    simp only [hm, hp, ite_true] at hc
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hu with rfl | rfl <;> omega
  · have hm1 : m % 2 = 1 := by omega
    have hp : (m + 4) % 2 ≠ 0 := by omega
    simp only [hm, hp, ite_false] at hc
    refine ⟨hm1, ?_⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hu with rfl | rfl <;> omega

/-- Apply the all-phase charge to any of the three independent original
roots. The stated suffix alternatives are explicit hypotheses here. -/
theorem returning_four_spacer_root_choices
    (C : Nat → Nat) (R : Nat → List Nat)
    (hR : ReturningNeutralRightCap C R) (k : Fin 3) (m d u : Nat)
    (hu : u = 1 ∨ u = 10)
    (hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 10 ∨ d = 12 ∨ d = 14)
    (hroot : R (76 * k.val) = 4 :: (List.replicate m 9 ++ [d,u,4])) :
    m % 2 = 1 ∧
      ((d = 1 ∧ u = 10) ∨ (d = 3 ∧ u = 1) ∨
       (d = 12 ∧ u = 10) ∨ (d = 14 ∧ u = 1)) := by
  have ht : 76 * k.val < 228 := by have hk := k.isLt; omega
  have hw := returning_neutral_constant_width C R hR
  have hp := returning_neutral_positive_width C R hR
  have hc := returning_neutral_charge_table C R hw hp hR ⟨76 * k.val, ht⟩
  have hphase : (76 * k.val) % 76 = 0 := by omega
  have hcharge : alternatingSum (R (76 * k.val)) % 11 =
      if (R (76 * k.val)).length % 2 = 0 then 8 else 1 := by
    rw [hw (76 * k.val) ht]
    by_cases he : (R 0).length % 2 = 0 <;>
      simpa [he, hphase, neutralEvenResidues, neutralOddResidues] using hc
  have hlen : (R (76 * k.val)).length = m + 4 := by
    rw [hroot]
    simp only [List.length_cons, List.length_append,
      List.length_replicate, List.length_nil]
  rw [hlen, hroot] at hcharge
  exact four_spacer_charge_options m d u hu hd hcharge

/-- The compatible-pair endpoint derives the suffix alternatives from
the original First228 interface. No independently guessed carry or
equality between the three root rows is introduced. -/
theorem compatible_four_spacer_root_choices
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : ReturningNeutralRightCap (fun t => leftCarry (P t) t) R)
    (k : Fin 3) (m d u : Nat)
    (hroot : R (76 * k.val) = 4 :: (List.replicate m 9 ++ [d,u,4])) :
    m % 2 = 1 ∧
      ((d = 1 ∧ u = 10) ∨ (d = 3 ∧ u = 1) ∨
       (d = 12 ∧ u = 10) ∨ (d = 14 ∧ u = 1)) := by
  obtain ⟨A, d', u', hu', hd', hs⟩ :=
    NeutralNineCompatiblePair.compatible_right_root_third_last P R hL hR k
  have hr :
      (4 :: u :: d :: ((List.replicate m 9).reverse ++ [4])) =
        4 :: u' :: d' :: A.reverse := by
    simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc]
      using congrArg List.reverse (hroot.symm.trans hs)
  have huEq : u = u' := (List.cons.inj (List.cons.inj hr).2).1
  have hdEq : d = d' :=
    (List.cons.inj (List.cons.inj (List.cons.inj hr).2).2).1
  have hu : u = 1 ∨ u = 10 := by simpa only [huEq] using hu'
  have hd : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 10 ∨ d = 12 ∨ d = 14 := by
    simpa only [hdEq] using hd'
  exact returning_four_spacer_root_choices
    (fun t => leftCarry (P t) t) R hR k m d u hu hd hroot

#print axioms four_spacer_charge
#print axioms four_spacer_charge_options
#print axioms returning_four_spacer_root_choices
#print axioms compatible_four_spacer_root_choices
end NeutralNineCap.FourSpacerReturn
