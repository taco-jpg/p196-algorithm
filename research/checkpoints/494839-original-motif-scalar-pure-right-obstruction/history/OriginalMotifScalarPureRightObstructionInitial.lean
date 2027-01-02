import P196.OriginalMotifScalarAliasLanguage
import P196.OriginalMotifScalarAliasPrefix
import P196.OriginalMotifScalarAliasTerminalExit

/-! SOURCE_ONLY_UNCOMPILED.
A pure right cap cannot occur on a positive complete nonzero scalar return.
A growth edge with pure target right cap has zero target central defect.
A flat edge with pure target right cap and nonzero source defect has pure
source cap, by exact output length and the qualified productive-stock law.
Backwards closure around the SAME supplied full return would force every
edge flat, contradicting the original returned right-resource theorem.
The finite outer prefix, suffix, true terminal center and all original
layouts remain in MotifEdge. No actual196 occurrence is claimed.
Private visibility adapters are literal retained donor declarations.
-/
namespace P196.OriginalMotifScalarPureRightObstruction

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue P196.OriginalMotifZeroDefectTransport
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarAliasLanguage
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

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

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

private theorem front_length (q : Nat) (xs : List Nat) :
    frontStock q xs ≤ xs.length ∧
      (frontStock q xs = xs.length ↔
        ∀ r : Nat, r ∈ xs → r = q) := by
  induction xs with
  | nil =>
    constructor
    · exact Nat.le_refl 0
    · constructor
      · intro _ r hr
        cases hr
      · intro _
        rfl
  | cons x xs ih =>
    by_cases hx : x = q
    · subst x
      have hf : frontStock q (q :: xs) = frontStock q xs + 1 := by
        simp only [frontStock, if_pos rfl]
      constructor
      · rw [hf]
        simp only [List.length_cons]
        omega
      · constructor
        · intro heq r hr
          have ht : frontStock q xs = xs.length := by
            rw [hf] at heq
            simp only [List.length_cons] at heq
            omega
          rcases List.mem_cons.mp hr with hr | hr
          · exact hr
          · exact ih.2.mp ht r hr
        · intro hall
          have ht : frontStock q xs = xs.length :=
            ih.2.mpr (fun r hr => hall r (List.Mem.tail q hr))
          rw [hf, ht]
          rfl
    · have hf : frontStock q (x :: xs) = 0 := by
        simp only [frontStock, if_neg hx]
      constructor
      · rw [hf]
        exact Nat.zero_le _
      · constructor
        · intro heq
          rw [hf] at heq
          simp only [List.length_cons] at heq
          omega
        · intro hall
          exact False.elim (hx (hall x (List.Mem.head xs)))

private theorem power_length (q n : Nat) :
    (motifPower [q] n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [motifPower, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem power_letters (q n : Nat) :
    ∀ r : Nat, r ∈ motifPower [q] n → r = q := by
  induction n with
  | zero =>
    intro r hr
    cases hr
  | succ n ih =>
    intro r hr
    change r ∈ [q] ++ motifPower [q] n at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with hr | hr
      · exact hr
      · cases hr
    · exact ih r hr

private theorem pure_output
    {a b : Frame} (e : MotifEdge a b) (q : Nat)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [q] e.rightAdded ++ b.right)
    (hPure : ∀ r : Nat, r ∈ b.right → r = q) :
    ∀ r : Nat,
      r ∈ e.outRight ++ (terminalExtra e.finish a.center).toList → r = q := by
  intro r hr
  rw [hLayout] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact power_letters q e.rightAdded r hr
  · exact hPure r hr

/-- Growth into a pure right cap collapses the target central defect.
The exact original full suffix layout includes the true terminal output. -/
theorem scalar_pure_right_target_growth_zero
    {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] e.rightAdded ++ b.right)
    (hPure : ∀ r : Nat, r ∈ b.right → r = 18-q) :
    centralDefect b = 0 := by
  have hOutput := pure_output e (18-q) hLayout hPure
  have hLetters : ∀ r : Nat, r ∈ a.right →
      r = q ∨ r = (if q = 6 then 15 else 3) := by
    intro r hr
    by_cases hs : r = q
    · exact Or.inl hs
    by_cases ha : r = (if q = 6 then 15 else 3)
    · exact Or.inr ha
    obtain ⟨P, x, R, hRight, hP, hx, hAlias⟩ :=
      first_outside q (if q = 6 then 15 else 3) a.right ⟨r, hr, hs, ha⟩
    obtain ⟨u, v, Y, hOut, _, _, _, hDifferent, _⟩ :=
      scalar_growth_alias_first_exit e q hq hMotif hGrowth
        P x R hRight hP hx hAlias
    have hMem : emit u x v.high ∈ e.outRight := by
      rw [hOut]
      exact List.mem_append.mpr (Or.inr (List.Mem.head Y))
    exact False.elim (hDifferent (hOutput _ (List.mem_append.mpr (Or.inl hMem))))
  have hCenter : a.center = none ∨ a.center = some q := by
    cases hc : a.center with
    | none => exact Or.inl hc
    | some c =>
      by_cases hSame : c = q
      · exact Or.inr (by simpa only [hSame] using hc)
      obtain ⟨y, _, _, hExtra, hDifferent, _⟩ :=
        scalar_growth_alias_terminal_exit e q hq hMotif hGrowth
          hLetters c hc hSame
      have hMem : y ∈ (terminalExtra e.finish a.center).toList := by
        rw [hExtra]
        exact List.Mem.head []
      exact False.elim (hDifferent (hOutput y
        (List.mem_append.mpr (Or.inr hMem))))
  have hTarget := edge_scalar_target e q hq hMotif
  have hLayout' :
      e.outRight ++ (terminalExtra e.finish a.center).toList =
        motifPower b.motif e.rightAdded ++ b.right := by
    simpa only [hTarget] using hLayout
  exact scalar_alias_language_growth_zero e q hq hMotif hGrowth
    hLayout' hLetters hCenter

private theorem flat_pure_predecessor
    {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hFlat : e.overflow = 0)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] e.rightAdded ++ b.right)
    (hNonzero : centralDefect a ≠ 0)
    (hPure : ∀ r : Nat, r ∈ b.right → r = 18-q) :
    ∀ r : Nat, r ∈ a.right → r = q := by
  have hPort : e.port.overflow = e.overflow := by
    have h := path_overflow e.prefixPath
    exact h
  have hFinish : e.finish.overflow = 0 :=
    (path_overflow e.suffix).trans (hPort.trans hFlat)
  have hExtra : terminalExtra e.finish a.center = none := by
    unfold terminalExtra
    rw [hFinish]
    rfl
  have hFlatLayout : e.outRight =
      motifPower [18-q] e.rightAdded ++ b.right := by
    simpa only [hExtra, Option.toList_none, List.append_nil] using hLayout
  have hLength : a.right.length = e.rightAdded + b.right.length := by
    have h := congrArg List.length hFlatLayout
    simpa only [path_length e.suffix, List.length_append, power_length] using h
  have hTargetStock : frontStock (18-q) b.right = b.right.length :=
    (front_length (18-q) b.right).2.mpr hPure
  have hBound : e.rightAdded + frontStock (18-q) b.right ≤
      frontStock q a.right := by
    by_cases hb : e.rightAdded + frontStock (18-q) b.right ≤
        frontStock q a.right
    · exact hb
    have hIncrease : frontStock q a.right <
        e.rightAdded + frontStock (18-q) b.right := by omega
    have hGrowth := (productive_scalar_right_sign e q hq hMotif
      hLayout hNonzero hIncrease).1
    omega
  have hSourceBound := (front_length q a.right).1
  apply (front_length q a.right).2.mp
  omega

private theorem pure_target_predecessor
    {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] e.rightAdded ++ b.right)
    (hSourceNonzero : centralDefect a ≠ 0)
    (hTargetNonzero : centralDefect b ≠ 0)
    (hPure : ∀ r : Nat, r ∈ b.right → r = 18-q) :
    (∀ r : Nat, r ∈ a.right → r = q) ∧ e.overflow = 0 := by
  have hFlat : e.overflow = 0 := by
    have hBinary := e.start_valid
    by_cases hz : e.overflow = 0
    · exact hz
    have hGrowth : e.overflow = 1 := by omega
    exact False.elim (hTargetNonzero
      (scalar_pure_right_target_growth_zero e q hq hMotif hGrowth hLayout hPure))
  exact ⟨flat_pure_predecessor e q hq hMotif hFlat hLayout hSourceNonzero hPure,
    hFlat⟩

/-- Every phase of a positive complete nonzero scalar return contains a
genuine non-scalar residual after its leading right stock. In particular,
the pure-cap empty-center contact alternatives cannot lie on such a return.
This is a full-return result, not a suffix-cycle claim. -/
theorem returned_scalar_right_has_residual
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∀ j, j ≤ p →
      frontStock ((f j).motif.getD 0 0) (f j).right < (f j).right.length := by
  let q : Nat → Nat := fun j => (f j).motif.getD 0 0
  let K : Nat → Nat := fun j => frontStock (q j) (f j).right
  let Pure : Nat → Prop := fun j =>
    ∀ r : Nat, r ∈ (f j).right → r = q j
  have hm : ∀ j, j ≤ p →
      (f j).motif = [6] ∨ (f j).motif = [12] := by
    intro j
    induction j with
    | zero => exact fun _ => hinitial
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h6 | h12
      · exact Or.inr (edge_scalar_target (e j (by omega))
          6 (Or.inl rfl) h6)
      · exact Or.inl (edge_scalar_target (e j (by omega))
          12 (Or.inr rfl) h12)
  have hq : ∀ j, j ≤ p → q j = 6 ∨ q j = 12 := by
    intro j hj
    change (f j).motif.getD 0 0 = 6 ∨ (f j).motif.getD 0 0 = 12
    rcases hm j hj with hh | hh
    · rw [hh]
      exact Or.inl rfl
    · rw [hh]
      exact Or.inr rfl
  have hmq : ∀ j, j ≤ p → (f j).motif = [q j] := by
    intro j hj
    change (f j).motif = [(f j).motif.getD 0 0]
    rcases hm j hj with hh | hh <;> rw [hh] <;> rfl
  have hnext : ∀ j, j < p → q (j+1) = 18-q j := by
    intro j hj
    have hs := edge_scalar_target (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega))
    have he := congrArg (fun B : List Nat => B.getD 0 0) hs
    exact he
  have hphase_nonzero : ∀ j, j ≤ p → centralDefect (f j) ≠ 0 := by
    intro j hj hz
    let F : Nat → Frame := fun r => f (j+r)
    let E : ∀ r, r < p-j → MotifEdge (F r) (F (r+1)) := by
      intro r hr
      dsimp only [F]
      simpa only [Nat.add_assoc] using e (j+r) (by omega)
    have hne : (F 0).motif ≠ [] := by
      change (f (j+0)).motif ≠ []
      rw [Nat.add_zero, hmq j hj]
      intro hnil
      cases hnil
    have hz0 : centralDefect (F 0) = 0 := by
      simpa only [F, Nat.add_zero] using hz
    have hend := (zero_defect_path (p-j) F E hne hz0).1
      (p-j) (Nat.le_refl _)
    have hindex : j + (p-j) = p := by omega
    have hfinal : centralDefect (f p) = 0 := by
      simpa only [F, hindex] using hend
    exact hNonzero (by simpa only [hreturn] using hfinal)
  have hLayout : ∀ j, ∀ hj : j < p,
      (e j hj).outRight ++
          (terminalExtra (e j hj).finish (f j).center).toList =
        motifPower [18-q j] (e j hj).rightAdded ++ (f (j+1)).right := by
    intro j hj
    have hRigid := returning_cycle_rigid_left p f e hreturn j hj
    have hTarget := edge_scalar_target (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega))
    simpa only [hTarget] using hRigid.2.2.2.2
  have hPureStep : ∀ j, ∀ hj : j < p, Pure (j+1) →
      Pure j ∧ (e j hj).overflow = 0 := by
    intro j hj hPure
    have hNext : ∀ r : Nat, r ∈ (f (j+1)).right → r = 18-q j := by
      intro r hr
      have h := hPure r hr
      simpa only [hnext j hj] using h
    exact pure_target_predecessor (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega)) (hLayout j hj)
      (hphase_nonzero j (by omega)) (hphase_nonzero (j+1) (by omega)) hNext
  have hBack : ∀ d a, a+d ≤ p → Pure (a+d) → Pure a := by
    intro d
    induction d with
    | zero =>
      intro a _ h
      simpa only [Nat.add_zero] using h
    | succ d ih =>
      intro a ha h
      have hIndex : a+(d+1) = (a+d)+1 := by omega
      have hPrevious : Pure (a+d) :=
        (hPureStep (a+d) (by omega) (by simpa only [hIndex] using h)).1
      exact ih a (by omega) hPrevious
  have hKreturn : K p = K 0 := by
    have hRight := congrArg Frame.right hreturn
    have hQreturn : q p = q 0 :=
      congrArg (fun a : Frame => a.motif.getD 0 0) hreturn
    change frontStock (q p) (f p).right = frontStock (q 0) (f 0).right
    rw [hQreturn, hRight]
  have hNonempty : (f 0).motif ≠ [] := by
    rw [hmq 0 (by omega)]
    intro h
    cases h
  intro r hr
  change K r < (f r).right.length
  by_cases hLess : K r < (f r).right.length
  · exact hLess
  have hBound : K r ≤ (f r).right.length :=
    (front_length (q r) (f r).right).1
  have hEqual : frontStock (q r) (f r).right = (f r).right.length := by
    change K r = (f r).right.length
    omega
  have hPureR : Pure r := (front_length (q r) (f r).right).2.mp hEqual
  have hPure0 : Pure 0 := by
    have h := hBack r 0 (by omega) (by simpa only [Nat.zero_add] using hPureR)
    exact h
  have hPureP : Pure p := by
    change ∀ z : Nat, z ∈ (f p).right → z = (f p).motif.getD 0 0
    rw [hreturn]
    exact hPure0
  have hPureAll : ∀ j, j ≤ p → Pure j := by
    intro j hj
    have hIndex : j+(p-j) = p := by omega
    exact hBack (p-j) j (by omega) (by simpa only [hIndex] using hPureP)
  obtain ⟨j, hj, hIncrease⟩ :=
    returned_right_resource_increases p hp f e hreturn hNonempty K hKreturn
  have hFlat := (hPureStep j hj (hPureAll (j+1) (by omega))).2
  have hIncrease' : frontStock (q j) (f j).right <
      (e j hj).rightAdded + frontStock (18-q j) (f (j+1)).right := by
    simpa only [K, hnext j hj] using hIncrease
  have hGrowth := (productive_scalar_right_sign (e j hj) (q j)
    (hq j (by omega)) (hmq j (by omega)) (hLayout j hj)
    (hphase_nonzero j (by omega)) hIncrease').1
  omega

#print axioms P196.OriginalMotifScalarPureRightObstruction.scalar_pure_right_target_growth_zero
#print axioms P196.OriginalMotifScalarPureRightObstruction.returned_scalar_right_has_residual

end P196.OriginalMotifScalarPureRightObstruction
