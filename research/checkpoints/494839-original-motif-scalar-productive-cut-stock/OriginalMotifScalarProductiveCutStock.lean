import P196.OriginalMotifScalarProductiveEscape
import P196.OriginalMotifScalarAliasTerminalExit

/-! SOURCE_ONLY_UNCOMPILED. The same productive phase of a supplied complete
nonzero scalar return has a genuine first exit from the scalar/alias prefix.
The prefix length is exactly rightAdded plus the target scalar front stock.
The exit is either an actual ordinary transition or the true terminal center.
No finite cap bound, full-return exclusion, or actual196 occurrence is assumed.
The private scalar-target and front-power adapters are literal qualified
visibility adapters; their source identities remain in the working packet. -/
namespace P196.OriginalMotifScalarProductiveCutStock

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarProductiveEscape
open P196.OriginalMotifScalarAliasPrefix
open P196.OriginalMotifScalarAliasTerminalExit
open P196.OriginalMotifStrictRightResource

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

private theorem front_power (q n : Nat) (xs : List Nat) :
    frontStock q (motifPower [q] n ++ xs) = n + frontStock q xs := by
  induction n with
  | zero =>
    simp only [motifPower, List.nil_append, Nat.zero_add]
  | succ n ih =>
    rw [motifPower, List.append_assoc]
    change frontStock q (q :: (motifPower [q] n ++ xs)) =
      n + 1 + frontStock q xs
    simp only [frontStock, if_pos rfl, ite_true]
    rw [ih]
    omega

private theorem first_outside (q a : Nat) (xs : List Nat)
    (hBad : ∃ r : Nat, r ∈ xs ∧ r ≠ q ∧ r ≠ a) :
    ∃ (P : List Nat) (r : Nat) (R : List Nat),
      xs = P ++ (r :: R) ∧
      (∀ z : Nat, z ∈ P → z = q ∨ z = a) ∧ r ≠ q ∧ r ≠ a := by
  revert hBad
  induction xs with
  | nil =>
      intro hBad
      obtain ⟨r, hr, _, _⟩ := hBad
      cases hr
  | cons x xs ih =>
      intro hBad
      by_cases hx : x = q ∨ x = a
      · have hTail : ∃ r : Nat, r ∈ xs ∧ r ≠ q ∧ r ≠ a := by
          obtain ⟨r, hr, hq, ha⟩ := hBad
          rcases List.mem_cons.mp hr with heq | hmem
          · rcases hx with h | h
            · exact False.elim (hq (heq.trans h))
            · exact False.elim (ha (heq.trans h))
          · exact ⟨r, hmem, hq, ha⟩
        obtain ⟨P, r, R, hRight, hLetters, hq, ha⟩ := ih hTail
        refine ⟨x :: P, r, R, ?_, ?_, hq, ha⟩
        · simpa only [List.cons_append] using congrArg (List.cons x) hRight
        · intro z hz
          rcases List.mem_cons.mp hz with heq | hmem
          · simpa only [heq] using hx
          · exact hLetters z hmem
      · refine ⟨[], x, xs, rfl, ?_, ?_, ?_⟩
        · intro z hz
          cases hz
        · intro h
          exact hx (Or.inl h)
        · intro h
          exact hx (Or.inr h)

private theorem exact_output_stock
    {a b : Frame} (e : MotifEdge a b)
    (q n y : Nat) (ys : List Nat) (hy : y ≠ q)
    (hOutput : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [q] n ++ (y :: ys))
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [q] e.rightAdded ++ b.right) :
    e.rightAdded + frontStock q b.right = n := by
  have h := congrArg (frontStock q) (hLayout.symm.trans hOutput)
  simpa only [front_power, frontStock, if_neg hy, Nat.add_zero] using h

theorem returned_scalar_productive_cut_stock
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∃ j, ∃ hj : j < p, ∃ q : Nat,
      (q = 6 ∨ q = 12) ∧ (f j).motif = [q] ∧
      (e j hj).overflow = 1 ∧
      ((q = 6 ∧ 0 < centralDefect (f j)) ∨
       (q = 12 ∧ centralDefect (f j) < 0)) ∧
      ∃ R0 : List Nat,
        (f j).right = motifPower [q] (frontStock q (f j).right) ++
          ((if q = 6 then 15 else 3) :: R0) ∧
      ∃ P : List Nat,
        (∀ z : Nat, z ∈ P → z = q ∨ z = (if q = 6 then 15 else 3)) ∧
        frontStock q (f j).right < P.length ∧
        (e j hj).rightAdded + frontStock (18-q) (f (j+1)).right = P.length ∧
        ((∃ (r : Nat) (R : List Nat) (u v : State) (Y : List Nat),
          (f j).right = P ++ (r :: R) ∧
          r ≠ q ∧ r ≠ (if q = 6 then 15 else 3) ∧
          (e j hj).outRight = motifPower [18-q] P.length ++
            (emit u r v.high :: Y) ∧
          PairPath (e j hj).port P (motifPower [18-q] P.length) u ∧
          Transition u r v ∧ PairPath v R Y (e j hj).finish ∧
          emit u r v.high ≠ 18-q ∧
          u.overflow = 1 ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
          u.delay = Int.ofNat ((if q = 6 then 6 else 3) - u.low + u.high)) ∨
         ∃ c y : Nat,
          (f j).right = P ∧ (f j).center = some c ∧ c ≠ q ∧
          (e j hj).outRight = motifPower [18-q] P.length ∧
          PairPath (e j hj).port P (motifPower [18-q] P.length)
            (e j hj).finish ∧
          terminalExtra (e j hj).finish (f j).center = some y ∧ y ≠ 18-q ∧
          (f (j+1)).center = none ∧
          (e j hj).finish.overflow = 1 ∧
          (e j hj).finish.low ≤ 1 ∧ (e j hj).finish.high ≤ 1 ∧
          (e j hj).finish.delay =
            Int.ofNat ((if q = 6 then 6 else 3) -
              (e j hj).finish.low + (e j hj).finish.high) ∧
          Terminal (e j hj).finish (f j).center) := by
  classical
  obtain ⟨j, hj, q, hq, hMotif, hGrowth, hIncrease, hSign, R0, hBirth, hEscape⟩ :=
    returned_scalar_productive_escape p hp f e hreturn hinitial hNonzero
  have hRigid := returning_cycle_rigid_left p f e hreturn j hj
  have hTarget := edge_scalar_target (e j hj) q hq hMotif
  have hLayout :
      (e j hj).outRight ++
        (terminalExtra (e j hj).finish (f j).center).toList =
      motifPower [18-q] (e j hj).rightAdded ++ (f (j+1)).right := by
    simpa only [hTarget] using hRigid.2.2.2.2
  refine ⟨j, hj, q, hq, hMotif, hGrowth, hSign, R0, hBirth, ?_⟩
  by_cases hBad : ∃ r : Nat, r ∈ (f j).right ∧ r ≠ q ∧
      r ≠ (if q = 6 then 15 else 3)
  · obtain ⟨P, r, R, hRight, hLetters, hNotQ, hNotAlias⟩ :=
      first_outside q (if q = 6 then 15 else 3) (f j).right hBad
    obtain ⟨u, v, Y, hOutput, hPrefix, hStep, hTail, hDifferent,
        hOverflow, hLow, hHigh, hDelay⟩ :=
      scalar_growth_alias_first_exit (e j hj) q hq hMotif hGrowth
        P r R hRight hLetters hNotQ hNotAlias
    have hWhole :
        (e j hj).outRight ++
          (terminalExtra (e j hj).finish (f j).center).toList =
        motifPower [18-q] P.length ++
          (emit u r v.high ::
            (Y ++ (terminalExtra (e j hj).finish (f j).center).toList)) := by
      rw [hOutput, List.append_assoc] <;> rfl
    have hCount := exact_output_stock (e j hj) (18-q) P.length
      (emit u r v.high)
      (Y ++ (terminalExtra (e j hj).finish (f j).center).toList)
      hDifferent hWhole hLayout
    refine ⟨P, hLetters, ?_, hCount, Or.inl ?_⟩
    · omega
    · exact ⟨r, R, u, v, Y, hRight, hNotQ, hNotAlias, hOutput, hPrefix,
        hStep, hTail, hDifferent, hOverflow, hLow, hHigh, hDelay⟩
  · have hLetters : ∀ z : Nat, z ∈ (f j).right →
        z = q ∨ z = (if q = 6 then 15 else 3) := by
      intro z hz
      by_cases hQ : z = q
      · exact Or.inl hQ
      · by_cases hA : z = (if q = 6 then 15 else 3)
        · exact Or.inr hA
        · exact False.elim (hBad ⟨z, hz, hQ, hA⟩)
    have hCenter : ∃ c : Nat, (f j).center = some c ∧ c ≠ q := by
      rcases hEscape with ⟨r, hr, hNotQ, hNotAlias⟩ | hc
      · have hrWhole : r ∈ (f j).right := by
          rw [hBirth]
          exact List.mem_append.mpr
            (Or.inr (List.mem_cons.mpr (Or.inr hr)))
        exact False.elim (hBad ⟨r, hrWhole, hNotQ, hNotAlias⟩)
      · exact hc
    obtain ⟨c, hCenter, hDifferentCenter⟩ := hCenter
    obtain ⟨y, hOutput, hPath, hExtra, hDifferent, hWhole, hTargetCenter,
        hOverflow, hLow, hHigh, hDelay, hTerminal⟩ :=
      scalar_growth_alias_terminal_exit (e j hj) q hq hMotif hGrowth
        hLetters c hCenter hDifferentCenter
    have hCount := exact_output_stock (e j hj) (18-q) (f j).right.length
      y [] hDifferent hWhole hLayout
    refine ⟨(f j).right, hLetters, ?_, hCount, Or.inr ?_⟩
    · omega
    · exact ⟨c, y, rfl, hCenter, hDifferentCenter, hOutput, hPath,
        hExtra, hDifferent, hTargetCenter, hOverflow, hLow, hHigh,
        hDelay, hTerminal⟩

#print axioms P196.OriginalMotifScalarProductiveCutStock.returned_scalar_productive_cut_stock

end P196.OriginalMotifScalarProductiveCutStock
