import P196.OriginalMotifScalarRightBirthSign
import P196.OriginalMotifStrictRightResource
import P196.OriginalMotifZeroDefectTransport

/-!
Zero leading right stock is absorbing for a complete nonzero-defect
scalar-six/twelve edge with its literal right layout. A positive complete
Frame return therefore has positive leading right stock at every phase.
The loop and suffix retain their original high carries; no phase-sign
preservation or equality of a suffix cut with the loop port is assumed.

Four private scalar/path adapters are literal qualified FlatDebt reuse.
The phase-class and nonzero-return fragments are literal from the reviewed
ScalarReturnedBirthSign source2f8059. The two public suppliers are used
through their complete original interfaces. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarRightStockPositive

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue P196.OriginalMotifZeroDefectTransport
open P196.OriginalMotifStrictRightResource P196.OriginalMotifScalarRightBirthSign

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem initial_path_low {h : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial h) xs ys s) :
    s.low ≤ 1 := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget hp (by exact Nat.zero_le 1)
  exact hl

private theorem singleton_loop_data {s : State} {q : Nat}
    {ys : List Nat} (hp : PairPath s [q] ys s) :
    Transition s q s ∧ ys = [emit s q s.high] := by
  cases hp with
  | cons hst htail =>
    cases htail
    exact ⟨hst, rfl⟩

private theorem edge_scalar_carries {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    e.port.low = q / 10 ∧ e.port.high = q / 10 := by
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  obtain ⟨he, _⟩ := singleton_loop_data hp
  have hl := initial_path_low e.prefixPath
  have hlo := congrArg State.low he.2.2.2.2
  change e.port.low = (q + e.port.low) / 10 at hlo
  have hhi := he.2.2.1
  have hhigh := he.2.2.2.1
  rcases hq with rfl | rfl <;> constructor <;> omega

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

private theorem head_transition
    {s t : State} {r : Nat} {rs ys : List Nat}
    (hp : PairPath s (r :: rs) ys t) :
    ∃ u : State, Transition s r u := by
  cases hp with
  | cons he ht => exact ⟨_, he⟩

/-- With exact original layout and nonzero defect, exhausted right stock
cannot be replenished at the next complete edge. -/
theorem scalar_zero_right_stock_absorbs
    {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] e.rightAdded ++ b.right)
    (hNonzero : centralDefect a ≠ 0)
    (hZero : frontStock q a.right = 0) :
    e.rightAdded = 0 ∧ frontStock (18-q) b.right = 0 := by
  have hsum : e.rightAdded + frontStock (18-q) b.right = 0 := by
    by_cases hz : e.rightAdded + frontStock (18-q) b.right = 0
    · exact hz
    · have hi : frontStock q a.right <
          e.rightAdded + frontStock (18-q) b.right := by omega
      obtain ⟨_, _, R, hR⟩ :=
        productive_scalar_right_sign e q hq hMotif hLayout hNonzero hi
      have hR' : a.right = (if q = 6 then 15 else 3) :: R := by
        simpa only [hZero, motifPower, List.nil_append] using hR
      have hp : PairPath e.port ((if q = 6 then 15 else 3) :: R)
          e.outRight e.finish := by
        simpa only [hR'] using e.suffix
      have hc := (edge_scalar_carries e q hq hMotif).2
      rcases hq with rfl | rfl
      · change PairPath e.port (15 :: R) e.outRight e.finish at hp
        obtain ⟨u, he⟩ := head_transition hp
        have hu := he.2.2.1
        have hh := he.2.2.2.1
        have hqdiv : (6 : Nat) / 10 = 0 := by decide
        rw [hqdiv] at hc
        have hd : (15 + u.high) / 10 = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hd, hc] at hh
        omega
      · change PairPath e.port (3 :: R) e.outRight e.finish at hp
        obtain ⟨u, he⟩ := head_transition hp
        have hu := he.2.2.1
        have hh := he.2.2.2.1
        have hqdiv : (12 : Nat) / 10 = 1 := by decide
        rw [hqdiv] at hc
        have hd : (3 + u.high) / 10 = 0 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hd, hc] at hh
        omega
  constructor <;> omega

/-- Every phase of a positive complete nonzero-defect scalar return has
at least one literal stock coefficient at the beginning of its right cap. -/
theorem returned_scalar_right_stock_pos
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∀ j, j ≤ p →
      0 < frontStock ((f j).motif.getD 0 0) (f j).right := by
  let q : Nat → Nat := fun j => (f j).motif.getD 0 0
  let K : Nat → Nat := fun j => frontStock (q j) (f j).right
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
  have hKreturn : K p = K 0 := by
    have hright := congrArg Frame.right hreturn
    have hqreturn : q p = q 0 :=
      congrArg (fun a : Frame => a.motif.getD 0 0) hreturn
    change frontStock (q p) (f p).right = frontStock (q 0) (f 0).right
    rw [hqreturn, hright]
  have hne : (f 0).motif ≠ [] := by
    rw [hmq 0 (by omega)]
    intro hnil
    cases hnil
  have hzero_step : ∀ j, ∀ hj : j < p, K j = 0 →
      (e j hj).rightAdded = 0 ∧ K (j+1) = 0 := by
    intro j hj hz
    have hrigid := returning_cycle_rigid_left p f e hreturn j hj
    have htarget := edge_scalar_target (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega))
    have hlayout :
        (e j hj).outRight ++
            (terminalExtra (e j hj).finish (f j).center).toList =
          motifPower [18-q j] (e j hj).rightAdded ++ (f (j+1)).right := by
      simpa only [htarget] using hrigid.2.2.2.2
    have hlocal := scalar_zero_right_stock_absorbs (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega)) hlayout
      (hphase_nonzero j (by omega)) hz
    refine ⟨hlocal.1, ?_⟩
    simpa only [K, hnext j hj] using hlocal.2
  have hforward_zero : ∀ d a, a+d ≤ p → K a = 0 → K (a+d) = 0 := by
    intro d
    induction d with
    | zero =>
      intro a ha hz
      simpa only [Nat.add_zero] using hz
    | succ d ih =>
      intro a ha hz
      have hprev : K (a+d) = 0 := ih a (by omega) hz
      have hnextzero := (hzero_step (a+d) (by omega) hprev).2
      have hi : a + (d+1) = (a+d)+1 := by omega
      simpa only [hi] using hnextzero
  obtain ⟨j, hj, hstrict⟩ :=
    returned_right_resource_increases p hp f e hreturn hne K hKreturn
  intro r hr
  change 0 < K r
  by_cases hz : K r = 0
  · have hend : K p = 0 := by
      have hh := hforward_zero (p-r) r (by omega) hz
      have hi : r + (p-r) = p := by omega
      simpa only [hi] using hh
    have hzero : K 0 = 0 := by
      simpa only [hKreturn] using hend
    have hjzero : K j = 0 := by
      have hh := hforward_zero j 0 (by omega) hzero
      simpa only [Nat.zero_add] using hh
    have hstep := hzero_step j hj hjzero
    omega
  · omega

#print axioms P196.OriginalMotifScalarRightStockPositive.scalar_zero_right_stock_absorbs
#print axioms P196.OriginalMotifScalarRightStockPositive.returned_scalar_right_stock_pos

end P196.OriginalMotifScalarRightStockPositive
