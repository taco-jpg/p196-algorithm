import P196.OriginalMotifScalarReturnedBirthSign
import P196.OriginalMotifScalarAliasLanguage

/-! SOURCE_ONLY_UNCOMPILED. A supplied complete nonzero scalar return has a
productive alias-birth phase with a genuine residual letter outside the
scalar/alias alphabet, or an actual present center different from the scalar.
The already-qualified birth selector is reused at the same phase, retaining
its exact stock inequality, defect sign and original right-cap decomposition.
The arbitrary-length language exclusion is a separate pending parent. -/
namespace P196.OriginalMotifScalarProductiveEscape

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarReturnedBirthSign
open P196.OriginalMotifScalarAliasLanguage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem singleton_power_letters (q n : Nat) :
    ∀ r : Nat, r ∈ motifPower [q] n → r = q := by
  induction n with
  | zero =>
    intro r hr
    cases hr
  | succ n ih =>
    intro r hr
    change r ∈ [q] ++ motifPower [q] n at hr
    rcases List.mem_append.mp hr with hHead | hTail
    · simpa only [List.mem_singleton] using hHead
    · exact ih r hTail

theorem returned_scalar_productive_escape
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∃ j, ∃ hj : j < p, ∃ q,
      (q = 6 ∨ q = 12) ∧ (f j).motif = [q] ∧
      (e j hj).overflow = 1 ∧
      frontStock q (f j).right <
        (e j hj).rightAdded + frontStock (18-q) (f (j+1)).right ∧
      ((q = 6 ∧ 0 < centralDefect (f j)) ∨
       (q = 12 ∧ centralDefect (f j) < 0)) ∧
      ∃ R, (f j).right = motifPower [q] (frontStock q (f j).right) ++
        ((if q = 6 then 15 else 3) :: R) ∧
      ((∃ r : Nat, r ∈ R ∧ r ≠ q ∧
          r ≠ (if q = 6 then 15 else 3)) ∨
       ∃ c : Nat, (f j).center = some c ∧ c ≠ q) := by
  classical
  obtain ⟨j, hj, q, hq, hMotif, hGrowth, hIncrease, hSign, R, hR⟩ :=
    returned_scalar_productive_birth_sign p hp f e hreturn hinitial hNonzero
  refine ⟨j, hj, q, hq, hMotif, hGrowth, hIncrease, hSign, R, hR, ?_⟩
  by_cases hLettersR : ∀ r : Nat, r ∈ R →
      r = q ∨ r = (if q = 6 then 15 else 3)
  · by_cases hCenter : (f j).center = none ∨ (f j).center = some q
    · have hLetters : ∀ r : Nat, r ∈ (f j).right →
          r = q ∨ r = (if q = 6 then 15 else 3) := by
        intro r hr
        rw [hR] at hr
        rcases List.mem_append.mp hr with hPrefix | hAliasTail
        · exact Or.inl (singleton_power_letters q (frontStock q (f j).right) r hPrefix)
        · rcases List.mem_cons.mp hAliasTail with hAlias | hTail
          · exact Or.inr hAlias
          · exact hLettersR r hTail
      have hFlat := returned_scalar_alias_language_flat
        p hp f e hreturn hNonzero j hj q hq hMotif hLetters hCenter
      omega
    · apply Or.inr
      cases hc : (f j).center with
      | none => exact False.elim (hCenter (Or.inl hc))
      | some c =>
        refine ⟨c, rfl, ?_⟩
        intro hEqual
        exact hCenter (Or.inr (by simpa only [hEqual] using hc))
  · apply Or.inl
    apply Classical.byContradiction
    intro hNone
    apply hLettersR
    intro r hr
    by_cases hScalar : r = q
    · exact Or.inl hScalar
    · by_cases hAlias : r = (if q = 6 then 15 else 3)
      · exact Or.inr hAlias
      · exact False.elim (hNone ⟨r, hr, hScalar, hAlias⟩)

end P196.OriginalMotifScalarProductiveEscape

#print axioms P196.OriginalMotifScalarProductiveEscape.returned_scalar_productive_escape
