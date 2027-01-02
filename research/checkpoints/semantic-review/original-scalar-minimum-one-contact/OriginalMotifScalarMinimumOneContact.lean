import P196.OriginalMotifScalarMinimumStockReset
import P196.OriginalMotifScalarNonresetAnchor
import P196.OriginalMotifScalarTwoPrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED. Necessary remaining contact classes on a supplied normalized complete nonzero scalar return. Both original suffix paths and true-center alternatives remain explicit; no return exclusion or original196 ancestry is asserted. -/
namespace P196.OriginalMotifScalarMinimumOneContact

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarMinimumStockReset
open P196.OriginalMotifScalarNonresetAnchor
open P196.OriginalMotifScalarTwoPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returned_scalar_minimum_one_contact
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0)
    (hAttained : ∃ r : Nat, r ≤ p ∧
      frontStock ((f r).motif.getD 0 0) (f r).right = 1) :
    ∃ j : Nat, ∃ hj : j < p, ∃ q : Nat, ∃ u : State,
      ∃ Y R : List Nat,
      (q = 6 ∨ q = 12) ∧ (f j).motif = [q] ∧
      (e j hj).overflow = 1 ∧ (f j).right = q :: R ∧
      (e j hj).outRight = [18-q] ++ Y ∧
      PairPath (e j hj).port [q] [18-q] u ∧
      PairPath u R Y (e j hj).finish ∧
      u.high ≠ (e j hj).port.high ∧
    frontStock q (f j).right = 1 ∧
      ((q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        0 < centralDefect (f j) ∧
        ((∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r = 9 ∨ 12 ≤ r) ∧ r ≤ 18) ∨
         ∃ c : Nat, R = [] ∧ (f j).center = some c ∧
          c % 2 = 0 ∧ 10 ≤ c ∧ c ≤ 18)) ∨
       (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        centralDefect (f j) < 0 ∧
        ((∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r ≤ 6 ∨ r = 9)) ∨
         ∃ c : Nat, R = [] ∧ (f j).center = some c ∧
          c % 2 = 0 ∧ c ≤ 8))) := by
  obtain ⟨m, hmPos, hMinimum, j, hj, q, u, Y, hq,
    hMotif, hStock, hGrowth, hRight, hOutput,
    hPrefix, hSuffix, hNonreset⟩ :=
    returned_scalar_minimum_stock_nonreset p hp f e hreturn hinitial hNonzero
  obtain ⟨r, hr, hAt⟩ := hAttained
  have hmLe : m ≤ 1 := by
    have h := hMinimum r hr
    simpa only [hAt] using h
  have hmOne : m = 1 := by omega
  subst m
  let R : List Nat := (f j).right.drop 1
  have hHead : (f j).right = q :: R := by
    simpa only [motifPower, List.append_nil, List.cons_append,
      List.nil_append] using hRight
  have hOut : (e j hj).outRight = [18-q] ++ Y := by
    simpa only [motifPower, List.append_nil] using hOutput
  have hPre : PairPath (e j hj).port [q] [18-q] u := by
    simpa only [motifPower, List.append_nil] using hPrefix
  have hTail : PairPath u R Y (e j hj).finish := hSuffix
  have hAnchor := scalar_single_stock_nonreset_anchor
    (e j hj) q hq hMotif hGrowth R hHead u Y hPre hTail hNonreset
  have hExcluded := returned_scalar_no_two_prefix
    p hp f e hreturn hinitial hNonzero j (by omega)
  refine ⟨j, hj, q, u, Y, R, hq, hMotif, hGrowth,
    hHead, hOut, hPre, hTail, hNonreset, hStock, ?_⟩
  rcases hAnchor.2 with
    ⟨hSix, hState, hSign, hRest⟩ | ⟨hTwelve, hState, hSign, hRest⟩
  · apply Or.inl
    refine ⟨hSix, hState, hSign, ?_⟩
    rcases hRest with hNonempty | hEmpty
    · obtain ⟨a, rs, v, hR, hTransition, hLower, hUpper⟩ := hNonempty
      have hNot : ¬ (a = 10 ∨ a = 11) := by
        intro hBad
        apply hExcluded
        apply Or.inl
        refine ⟨?_, a, rs, hBad, ?_⟩
        · simpa only [hSix] using hMotif
        · simpa only [hSix, hR] using hHead
      exact Or.inl ⟨a, rs, v, hR, hTransition, by omega, hUpper⟩
    · exact Or.inr hEmpty
  · apply Or.inr
    refine ⟨hTwelve, hState, hSign, ?_⟩
    rcases hRest with hNonempty | hEmpty
    · obtain ⟨a, rs, v, hR, hTransition, hUpper⟩ := hNonempty
      have hNot : ¬ (a = 7 ∨ a = 8) := by
        intro hBad
        apply hExcluded
        apply Or.inr
        refine ⟨?_, a, rs, hBad, ?_⟩
        · simpa only [hTwelve] using hMotif
        · simpa only [hTwelve, hR] using hHead
      exact Or.inl ⟨a, rs, v, hR, hTransition, by omega⟩
    · exact Or.inr hEmpty

#print axioms P196.OriginalMotifScalarMinimumOneContact.returned_scalar_minimum_one_contact

end P196.OriginalMotifScalarMinimumOneContact
