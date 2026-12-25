import P196.NeutralNineCap.EightBulkMass

/-! Necessary omitted-tail mass compatibility for the original physical
right-cap relation.  The reference prefix is not asserted to have a physical
completion.  No finite graph, new clock table, or period compression is used.
-/
namespace NeutralNineCap.EightBulkReferenceTailMass

open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkMass

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

/-- The two tails belong to the same complete accepted original-frame edge. -/
theorem omitted_tail_mass_step (t : Nat) (P Q T U : List Nat)
    (ha : Accept (rightFrameAt t)
      (word t ++ (P ++ T))
      (word (EightBulkRotation.next t) ++ (Q ++ U))) :
    (Q.sum + U.sum) % 9 =
      (2 * (P.sum + T.sum) + massOffset t) % 9 := by
  have hm := right_cap_mass_step_nat t (P ++ T) (Q ++ U) ha
  simpa only [Agent2Exterior.sum_append] using hm

/-- Any complete physical edge with the same phase-one and phase-two
four-cell reference prefixes must satisfy this omitted-tail congruence.
The tails remain arbitrary finite lists; full Accept couples them. -/
theorem reference_prefix_tail_mass_phase_one (T U : List Nat)
    (ha : Accept (rightFrameAt 1)
      (word 1 ++ ((word 1).take 4 ++ T))
      (word 2 ++ ((word 2).take 4 ++ U))) :
    U.sum % 9 = (2 * T.sum) % 9 := by
  have hm := omitted_tail_mass_step 1
    ((word 1).take 4) ((word 2).take 4) T U ha
  change (29 + U.sum) % 9 = (2 * (42 + T.sum) + 8) % 9 at hm
  omega

/-- The particular completion R(t)=word(t) already fails its phase-one
complete physical edge: the accepted mass identity would give 3=2.
This does not rule out different completions of the same four-cell prefix. -/
theorem reference_completion_not_accepted_phase_one :
    ¬ Accept (rightFrameAt 1)
      (word 1 ++ word 1) (word 2 ++ word 2) := by
  intro ha
  have hm := right_cap_mass_step_nat 1 (word 1) (word 2) ha
  change (3 : Nat) = 2 at hm
  omega

/-- The same failed phase-one edge is present in every positive original
304*k return.  No shorter return or independent tail is substituted. -/
theorem reference_completion_not_returning (k : Nat) (hk : 0 < k) :
    ¬ ReturningRightCaps (304 * k) word := by
  intro h
  have hlt : 1 < 304 * k := by omega
  have hmod : (1 + 1) % (304 * k) = 2 :=
    Nat.mod_eq_of_lt (by omega)
  have ha := h 1 hlt
  change Accept (rightFrameAt 1) (word 1 ++ word 1)
    (word 2 ++ word ((1 + 1) % (304 * k))) at ha
  rw [hmod] at ha
  exact reference_completion_not_accepted_phase_one ha

#print axioms NeutralNineCap.EightBulkReferenceTailMass.omitted_tail_mass_step
#print axioms NeutralNineCap.EightBulkReferenceTailMass.reference_prefix_tail_mass_phase_one
#print axioms NeutralNineCap.EightBulkReferenceTailMass.reference_completion_not_accepted_phase_one
#print axioms NeutralNineCap.EightBulkReferenceTailMass.reference_completion_not_returning

end NeutralNineCap.EightBulkReferenceTailMass
