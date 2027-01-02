import P196.OriginalMotifScalarMinimumOneContact

/-! SOURCE_ONLY_UNCOMPILED. Two extreme empty-residual center contacts force
a forbidden next-phase prefix on a supplied complete scalar return.
Original paths, target positive stock, wrap endpoint and true centers remain.
No complete-return exclusion or original196 ancestry is asserted. -/
namespace P196.OriginalMotifScalarContactCenterExclusion

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarRightStockPositive
open P196.OriginalMotifScalarTwoPrefixObstruction
open P196.OriginalMotifScalarMinimumOneContact

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem edge_scalar_target {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    b.motif = [18 - q] := by
  have hl := edge_motif_length e
  rw [hm] at hl
  change b.motif.length = 1 at hl
  have hnot : (9 : Nat) ∉ a.motif := by
    rw [hm]
    rcases hq with rfl | rfl <;> simp
  have hmass := motif_edge_charge_no_nine e hnot
  cases hb : b.motif with
  | nil =>
    simp only [hb, List.length_nil] at hl
    omega
  | cons r rs =>
    have hrs : rs = [] := List.length_eq_zero.mp (by
      simp only [hb, List.length_cons] at hl
      omega)
    rw [hm, hb, hrs] at hmass
    rcases hq with rfl | rfl
    · change r + 0 + 9 * 0 = 2 * (6 + 0) at hmass
      have hr : r = 12 := by omega
      simp only [hb, hrs, hr]
    · change r + 0 + 9 * 2 = 2 * (12 + 0) at hmass
      have hr : r = 6 := by omega
      simp only [hb, hrs, hr]

private theorem frontStock_pos_head
    {q : Nat} {xs : List Nat} (h : 0 < frontStock q xs) :
    ∃ R : List Nat, xs = q :: R := by
  cases xs with
  | nil =>
    change 0 < 0 at h
    omega
  | cons r rs =>
    by_cases he : r = q
    · subst r
      exact ⟨rs, rfl⟩
    · have hz : frontStock q (r :: rs) = 0 := by
        simp only [frontStock, if_neg he]
      omega

private theorem two_output_layout
    (q x y g : Nat) (zs extra R : List Nat)
    (h : (x :: y :: zs) ++ extra =
      motifPower [q] g ++ (q :: R)) :
    x = q ∧ (y ≠ q → g = 0) := by
  constructor
  · cases g <;>
      simp only [motifPower, List.cons_append, List.nil_append] at h <;>
      exact (List.cons.inj h).1
  · intro hne
    cases g with
    | zero => rfl
    | succ n =>
      have hhead : ∃ W : List Nat,
          motifPower [q] n ++ (q :: R) = q :: W := by
        cases n with
        | zero => exact ⟨R, rfl⟩
        | succ m =>
          refine ⟨motifPower [q] m ++ (q :: R), ?_⟩
          simp only [motifPower, List.cons_append, List.nil_append]
      obtain ⟨W, hW⟩ := hhead
      have hh : x :: y :: (zs ++ extra) = q :: q :: W := by
        simpa only [motifPower, List.cons_append, List.nil_append, hW] using h
      exact False.elim (hne (List.cons.inj (List.cons.inj hh).2).1)
private theorem empty_path_data
    (s t : State) (Y : List Nat) (h : PairPath s [] Y t) :
    Y = [] ∧ t = s := by
  cases h
  exact ⟨rfl, rfl⟩

theorem returned_scalar_no_empty_extreme_contact
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0)
    (j : Nat) (hj : j < p) (q : Nat)
    (hMotif : (f j).motif = [q])
    (u : State) (Y : List Nat)
    (hRight : (f j).right = [q])
    (hOutput : (e j hj).outRight = [18-q] ++ Y)
    (hTail : PairPath u [] Y (e j hj).finish)
    (hExtreme :
      (q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        (f j).center = some 10) ∨
      (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        (f j).center = some 8)) : False := by
  obtain ⟨hY, hFinish⟩ := empty_path_data u (e j hj).finish Y hTail
  have hLayout := (returning_cycle_rigid_left p f e hreturn j hj).2.2.2.2
  have hPositive := returned_scalar_right_stock_pos
    p hp f e hreturn hinitial hNonzero (j+1) (by omega)
  have hExcluded := returned_scalar_no_two_prefix
    p hp f e hreturn hinitial hNonzero (j+1) (by omega)
  rcases hExtreme with ⟨hSix, hState, hCenter⟩ | ⟨hTwelve, hState, hCenter⟩
  · subst q
    have hTarget : (f (j+1)).motif = [12] := by
      simpa only using edge_scalar_target (e j hj) 6 (Or.inl rfl) hMotif
    have hWord : (e j hj).outRight ++
        (terminalExtra (e j hj).finish (f j).center).toList = [12,7] := by
      rw [hOutput, hY, hFinish, hState, hCenter]
      rfl
    have hEq : [12,7] =
        motifPower [12] (e j hj).rightAdded ++ (f (j+1)).right := by
      simpa only [hWord, hTarget] using hLayout
    have hPos : 0 < frontStock 12 (f (j+1)).right := by
      simpa [hTarget] using hPositive
    obtain ⟨B, hB⟩ := frontStock_pos_head hPos
    have hTwo : (12 :: 7 :: ([] : List Nat)) ++ [] =
        motifPower [12] (e j hj).rightAdded ++ (12 :: B) := by
      simpa only [List.append_nil, hB] using hEq
    have hGain : (e j hj).rightAdded = 0 :=
      (two_output_layout 12 12 7 (e j hj).rightAdded [] [] B hTwo).2 (by decide)
    have hR : (f (j+1)).right = [12,7] := by
      simpa only [hGain, motifPower, List.nil_append] using hEq.symm
    exact hExcluded (Or.inr ⟨hTarget, 7, [], Or.inl rfl, hR⟩)
  · subst q
    have hTarget : (f (j+1)).motif = [6] := by
      simpa only using edge_scalar_target (e j hj) 12 (Or.inr rfl) hMotif
    have hWord : (e j hj).outRight ++
        (terminalExtra (e j hj).finish (f j).center).toList = [6,11] := by
      rw [hOutput, hY, hFinish, hState, hCenter]
      rfl
    have hEq : [6,11] =
        motifPower [6] (e j hj).rightAdded ++ (f (j+1)).right := by
      simpa only [hWord, hTarget] using hLayout
    have hPos : 0 < frontStock 6 (f (j+1)).right := by
      simpa [hTarget] using hPositive
    obtain ⟨B, hB⟩ := frontStock_pos_head hPos
    have hTwo : (6 :: 11 :: ([] : List Nat)) ++ [] =
        motifPower [6] (e j hj).rightAdded ++ (6 :: B) := by
      simpa only [List.append_nil, hB] using hEq
    have hGain : (e j hj).rightAdded = 0 :=
      (two_output_layout 6 6 11 (e j hj).rightAdded [] [] B hTwo).2 (by decide)
    have hR : (f (j+1)).right = [6,11] := by
      simpa only [hGain, motifPower, List.nil_append] using hEq.symm
    exact hExcluded (Or.inl ⟨hTarget, 11, [], Or.inr rfl, hR⟩)

theorem returned_scalar_minimum_one_contact_strict_centers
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
          c % 2 = 0 ∧ 12 ≤ c ∧ c ≤ 18)) ∨
       (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        centralDefect (f j) < 0 ∧
        ((∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r ≤ 6 ∨ r = 9)) ∨
         ∃ c : Nat, R = [] ∧ (f j).center = some c ∧
          c % 2 = 0 ∧ c ≤ 6))) := by
  obtain ⟨j, hj, q, u, Y, R, hq, hMotif, hGrowth, hRight, hOutput,
    hPrefix, hTail, hNonreset, hStock, hRest⟩ :=
    returned_scalar_minimum_one_contact p hp f e hreturn hinitial hNonzero hAttained
  refine ⟨j, hj, q, u, Y, R, hq, hMotif, hGrowth, hRight, hOutput,
    hPrefix, hTail, hNonreset, hStock, ?_⟩
  rcases hRest with ⟨hSix, hState, hSign, hRemaining⟩ |
    ⟨hTwelve, hState, hSign, hRemaining⟩
  · apply Or.inl
    refine ⟨hSix, hState, hSign, ?_⟩
    rcases hRemaining with hNonempty | hEmpty
    · exact Or.inl hNonempty
    · obtain ⟨c, hR, hCenter, hEven, hLower, hUpper⟩ := hEmpty
      have hNot : c ≠ 10 := by
        intro hc
        have hRightNil : (f j).right = [q] := by
          simpa only [hR] using hRight
        have hTailNil : PairPath u [] Y (e j hj).finish := by
          simpa only [hR] using hTail
        apply returned_scalar_no_empty_extreme_contact
          p hp f e hreturn hinitial hNonzero j hj q hMotif u Y
          hRightNil hOutput hTailNil
        exact Or.inl ⟨hSix, hState, by simpa only [hc] using hCenter⟩
      exact Or.inr ⟨c, hR, hCenter, hEven, by omega, hUpper⟩
  · apply Or.inr
    refine ⟨hTwelve, hState, hSign, ?_⟩
    rcases hRemaining with hNonempty | hEmpty
    · exact Or.inl hNonempty
    · obtain ⟨c, hR, hCenter, hEven, hUpper⟩ := hEmpty
      have hNot : c ≠ 8 := by
        intro hc
        have hRightNil : (f j).right = [q] := by
          simpa only [hR] using hRight
        have hTailNil : PairPath u [] Y (e j hj).finish := by
          simpa only [hR] using hTail
        apply returned_scalar_no_empty_extreme_contact
          p hp f e hreturn hinitial hNonzero j hj q hMotif u Y
          hRightNil hOutput hTailNil
        exact Or.inr ⟨hTwelve, hState, by simpa only [hc] using hCenter⟩
      exact Or.inr ⟨c, hR, hCenter, hEven, by omega⟩

#print axioms P196.OriginalMotifScalarContactCenterExclusion.returned_scalar_no_empty_extreme_contact
#print axioms P196.OriginalMotifScalarContactCenterExclusion.returned_scalar_minimum_one_contact_strict_centers

end P196.OriginalMotifScalarContactCenterExclusion
