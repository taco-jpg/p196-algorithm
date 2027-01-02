import P196.OriginalMotifScalarMinimumOneContact
import P196.OriginalMotifScalarCanonicalContact
import P196.OriginalMotifScalarPureRightObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Ordinary residual contacts on the same supplied complete nonzero scalar return.
The minimum-one and canonical witnesses are reused directly. Only the empty
residual alternatives are removed using the full-return pure-cap obstruction.
The canonical conclusion retains every original strip, calendar, boundary,
gain, true-center and complete Word exponent-shift identity. No exclusion
of all residual-cap returns or actual196 occurrence is claimed.
-/
namespace P196.OriginalMotifScalarOrdinaryContact

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarMinimumOneContact
open P196.OriginalMotifScalarCanonicalContact
open P196.OriginalMotifScalarPureRightObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem stock_one_tail_nonempty
    (a : Frame) (q : Nat) (R : List Nat)
    (hMotif : a.motif = [q]) (hRight : a.right = q :: R)
    (hStock : frontStock q a.right = 1)
    (hResidual : frontStock (a.motif.getD 0 0) a.right < a.right.length) :
    R ≠ [] := by
  have hQ : a.motif.getD 0 0 = q := by
    rw [hMotif] <;> rfl
  rw [hQ, hStock] at hResidual
  intro hNil
  rw [hRight, hNil] at hResidual
  change 1 < 1 at hResidual
  exact (Nat.lt_irrefl 1) hResidual

theorem returned_scalar_minimum_one_ordinary_contact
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
    R ≠ [] ∧
      ((q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        0 < centralDefect (f j) ∧
        ∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r = 9 ∨ 12 ≤ r) ∧ r ≤ 18) ∨
       (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        centralDefect (f j) < 0 ∧
        ∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r ≤ 6 ∨ r = 9))) := by
  obtain ⟨j, hj, q, u, Y, R, hq, hMotif, hGrowth, hRight, hOutput,
    hPrefix, hSuffix, hNonreset, hStock, hCases⟩ :=
    returned_scalar_minimum_one_contact p hp f e hreturn hinitial hNonzero hAttained
  have hResidual := returned_scalar_right_has_residual
    p hp f e hreturn hinitial hNonzero j (Nat.le_of_lt hj)
  have hTailNonempty : R ≠ [] :=
    stock_one_tail_nonempty (f j) q R hMotif hRight hStock hResidual
  refine ⟨j, hj, q, u, Y, R, hq, hMotif, hGrowth, hRight, hOutput,
    hPrefix, hSuffix, hNonreset, hStock, hTailNonempty, ?_⟩
  rcases hCases with hSix | hTwelve
  · rcases hSix with ⟨hSix, hState, hSign, hRest⟩
    apply Or.inl
    refine ⟨hSix, hState, hSign, ?_⟩
    rcases hRest with hOrdinary | hEmpty
    · exact hOrdinary
    · obtain ⟨c, hNil, _⟩ := hEmpty
      exact False.elim (hTailNonempty hNil)
  · rcases hTwelve with ⟨hTwelve, hState, hSign, hRest⟩
    apply Or.inr
    refine ⟨hTwelve, hState, hSign, ?_⟩
    rcases hRest with hOrdinary | hEmpty
    · exact hOrdinary
    · obtain ⟨c, hNil, _⟩ := hEmpty
      exact False.elim (hTailNonempty hNil)

theorem returned_scalar_canonical_ordinary_contact
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∃ (d : Nat) (F : Nat → Frame)
      (E : ∀ j, j < p → MotifEdge (F j) (F (j+1))),
      F p = F 0 ∧
      (∀ j, F j =
        (⟨(f j).left, (f j).motif, (f j).right.drop d, (f j).center⟩ : Frame)) ∧
      (∀ j (hj : j < p),
        (E j hj).overflow = (e j hj).overflow ∧
        (E j hj).port = (e j hj).port ∧
        (E j hj).finish = (e j hj).finish ∧
        (E j hj).outLeft = (e j hj).outLeft ∧
        (E j hj).outMotif = (e j hj).outMotif ∧
        (E j hj).bridge = (e j hj).bridge ∧
        (E j hj).added = (e j hj).added ∧
        (E j hj).leftAdded = (e j hj).leftAdded ∧
        (E j hj).rightAdded = (e j hj).rightAdded ∧
        (e j hj).outRight =
          motifPower (f (j+1)).motif d ++ (E j hj).outRight) ∧
      centralDefect (F 0) ≠ 0 ∧
      (∀ j, j ≤ p →
        frontStock ((f j).motif.getD 0 0) (f j).right =
          d + frontStock ((F j).motif.getD 0 0) (F j).right ∧
        1 ≤ frontStock ((F j).motif.getD 0 0) (F j).right ∧
        (f j).right.length = d + (F j).right.length ∧
        ∀ k : Nat, (f j).word k = (F j).word (k+d)) ∧
    ∃ j : Nat, ∃ hj : j < p, ∃ q : Nat, ∃ u : State,
      ∃ Y R : List Nat,
      (q = 6 ∨ q = 12) ∧ (F j).motif = [q] ∧
      (E j hj).overflow = 1 ∧ (F j).right = q :: R ∧
      (E j hj).outRight = [18-q] ++ Y ∧
      PairPath (E j hj).port [q] [18-q] u ∧
      PairPath u R Y (E j hj).finish ∧
      u.high ≠ (E j hj).port.high ∧
    frontStock q (F j).right = 1 ∧
    R ≠ [] ∧
      ((q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        0 < centralDefect (F j) ∧
        ∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r = 9 ∨ 12 ≤ r) ∧ r ≤ 18) ∨
       (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        centralDefect (F j) < 0 ∧
        ∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r ≤ 6 ∨ r = 9))) := by
  obtain ⟨d, F, E, hReturn, hFrames, hEdges, hNonzeroF, hStockData,
    j, hj, q, u, Y, R, hq, hMotif, hGrowth, hRight, hOutput,
    hPrefix, hSuffix, hNonreset, hStock, hCases⟩ :=
    returned_scalar_canonical_contact p hp f e hreturn hinitial hNonzero
  have hInitialF : (F 0).motif = [6] ∨ (F 0).motif = [12] := by
    simpa only [hFrames 0] using hinitial
  have hResidual := returned_scalar_right_has_residual
    p hp F E hReturn hInitialF hNonzeroF j (Nat.le_of_lt hj)
  have hTailNonempty : R ≠ [] :=
    stock_one_tail_nonempty (F j) q R hMotif hRight hStock hResidual
  refine ⟨d, F, E, hReturn, hFrames, hEdges, hNonzeroF, hStockData,
    j, hj, q, u, Y, R, hq, hMotif, hGrowth, hRight, hOutput,
    hPrefix, hSuffix, hNonreset, hStock, hTailNonempty, ?_⟩
  rcases hCases with hSix | hTwelve
  · rcases hSix with ⟨hSix, hState, hSign, hRest⟩
    apply Or.inl
    refine ⟨hSix, hState, hSign, ?_⟩
    rcases hRest with hOrdinary | hEmpty
    · exact hOrdinary
    · obtain ⟨c, hNil, _⟩ := hEmpty
      exact False.elim (hTailNonempty hNil)
  · rcases hTwelve with ⟨hTwelve, hState, hSign, hRest⟩
    apply Or.inr
    refine ⟨hTwelve, hState, hSign, ?_⟩
    rcases hRest with hOrdinary | hEmpty
    · exact hOrdinary
    · obtain ⟨c, hNil, _⟩ := hEmpty
      exact False.elim (hTailNonempty hNil)

#print axioms P196.OriginalMotifScalarOrdinaryContact.returned_scalar_minimum_one_ordinary_contact
#print axioms P196.OriginalMotifScalarOrdinaryContact.returned_scalar_canonical_ordinary_contact

end P196.OriginalMotifScalarOrdinaryContact
