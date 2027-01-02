import P196.OriginalMotifScalarFlatDebt
import P196.OriginalMotifStrictRightResource

/-! SOURCE_ONLY_UNCOMPILED.
Positive literal LEFT scalar stock on a supplied positive full return.
Original edges, finite caps, true centers and calendar are retained.
No nonzero central-defect premise or actual196 entry is assumed.
Ten private adapters are literal from qualified TwoPrefix bad2754a97802472953df8258a299cea47b12cc3
and GrowthDebt dad09b674cc4c9ebd9b60251b871879f899015b6.
-/
namespace P196.OriginalMotifScalarLeftStockPositive
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifScalarFlatDebt P196.OriginalMotifStrictRightResource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def scalarPort (h q : Nat) : State :=
  if q = 6 then ⟨h, 0, 0, if h = 0 then -1 else 6, true⟩
  else ⟨h, 1, 1, if h = 0 then -1 else 3, true⟩

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

private theorem scalar_loop_state {h q : Nat} {s : State}
    {ys : List Nat} (hp : PairPath s [q] ys s)
    (hq : q = 6 ∨ q = 12) (hlow : s.low ≤ 1)
    (hoverflow : s.overflow = h) :
    s = scalarPort h q ∧ ys = [18 - q] := by
  cases hp with
  | cons he ht =>
    cases ht
    have hlo := congrArg State.low he.2.2.2.2
    change s.low = (q + s.low) / 10 at hlo
    have hhi := he.2.2.1
    have hh := he.2.2.2.1
    rcases hq with rfl | rfl
    · have hslo : s.low = 0 := by omega
      have hshi : s.high = 0 := by omega
      have hs : s = scalarPort h 6 := by
        calc
          s = nextState s 6 s.high := he.2.2.2.2
          _ = scalarPort h 6 := by
            simp only [nextState, scalarPort, if_pos rfl,
              hoverflow, hslo, hshi] <;> rfl
      refine ⟨hs, ?_⟩
      rw [hs]
      by_cases hz : h = 0
      · simp only [emit, scalarPort, if_pos rfl, ite_true, if_pos hz] <;> rfl
      · simp only [emit, scalarPort, if_pos rfl, ite_true, if_neg hz] <;> rfl
    · have hslo : s.low = 1 := by omega
      have hshi : s.high = 1 := by omega
      have hne : ¬ (12 : Nat) = 6 := by decide
      have hs : s = scalarPort h 12 := by
        calc
          s = nextState s 12 s.high := he.2.2.2.2
          _ = scalarPort h 12 := by
            simp only [nextState, scalarPort, if_neg hne,
              hoverflow, hslo, hshi] <;> rfl
      refine ⟨hs, ?_⟩
      rw [hs]
      by_cases hz : h = 0
      · simp only [emit, scalarPort, if_neg hne, if_pos hz] <;> rfl
      · simp only [emit, scalarPort, if_neg hne, if_neg hz] <;> rfl

private theorem initial_path_low {h : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial h) xs ys s) :
    s.low ≤ 1 := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget hp (by exact Nat.zero_le 1)
  exact hl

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

private theorem edge_scalar_port {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    e.port = scalarPort e.overflow q := by
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  have hl := initial_path_low e.prefixPath
  have ho := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at ho
  exact (scalar_loop_state hp hq hl ho).1

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem path_nil_end {s t : State} {ys : List Nat}
    (hp : PairPath s [] ys t) : t = s := by
  cases hp
  rfl

private theorem last_decompose (xs : List Nat) (hne : xs ≠ []) :
    xs = xs.dropLast ++ [xs.getLastD 0] := by
  have he : xs.getLastD 0 = xs.getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne]
    rfl
  rw [he]
  exact (List.dropLast_concat_getLast hne).symm

private theorem path_snoc {s u : State} {xs ys : List Nat} {a b : Nat}
    (hp : PairPath s (xs ++ [a]) (ys ++ [b]) u)
    (hlen : xs.length = ys.length) :
    ∃ t : State, PairPath s xs ys t ∧ Transition t a u ∧
      emit t a u.high = b := by
  induction xs generalizing s ys with
  | nil =>
    have hn : ys = [] := List.length_eq_zero.mp (by
      simp only [List.length_nil] at hlen
      omega)
    subst ys
    cases hp with
    | cons he ht =>
      cases ht
      exact ⟨s, PairPath.nil s, he, rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons y ys =>
      have hlen' : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        omega
      cases hp with
      | cons he ht =>
        obtain ⟨v, hp', hf, hem⟩ := ih ht hlen'
        exact ⟨v, PairPath.cons he hp', hf, hem⟩

/-- Maximal literal scalar suffix of the original left cap. -/
def leftStock (q : Nat) (xs : List Nat) : Nat :=
  (xs.reverse.takeWhile (fun x => decide (x = q))).length

/-- The complete loop port forces a growing edge's last input to be scalar. -/
theorem scalar_growth_left_stock_pos {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (hg : e.overflow = 1) : 0 < leftStock q a.left := by
  have hport := edge_scalar_port e q hq hm
  rw [hg] at hport
  have hne : a.left ≠ [] := by
    intro hn
    have hp0 : PairPath (initial e.overflow) [] e.outLeft e.port := by
      simpa only [hn] using e.prefixPath
    have hs := congrArg State.started (path_nil_end hp0)
    rw [hport] at hs
    rcases hq with rfl | rfl <;> simp [scalarPort, initial] at hs
  have hlen := path_length e.prefixPath
  have hyne : e.outLeft ≠ [] := by
    intro hn
    rw [hn] at hlen
    have hz : a.left.length = 0 := by
      simp only [List.length_nil] at hlen
      omega
    exact hne (List.length_eq_zero.mp hz)
  have hx := last_decompose a.left hne
  have hy := last_decompose e.outLeft hyne
  have hp := e.prefixPath
  rw [hx, hy] at hp
  have hshort : a.left.dropLast.length = e.outLeft.dropLast.length := by
    simp only [List.length_dropLast]
    omega
  obtain ⟨u, hu, he, _⟩ := path_snoc hp hshort
  have hul := initial_path_low hu
  have huo := path_overflow hu
  change u.overflow = e.overflow at huo
  rw [hg] at huo
  have hl := congrArg State.low he.2.2.2.2
  change e.port.low = (a.left.getLastD 0 + u.low) / 10 at hl
  have hd := congrArg State.delay he.2.2.2.2
  change e.port.delay =
    (if u.overflow = 0 then -1
      else Int.ofNat ((a.left.getLastD 0 + e.port.high) % 10)) at hd
  rw [huo, if_neg (by decide : ¬ (1 : Nat) = 0)] at hd
  have hdn := congrArg Int.toNat hd
  change e.port.delay.toNat = (a.left.getLastD 0 + e.port.high) % 10 at hdn
  have hr := he.1
  have hlast : a.left.getLastD 0 = q := by
    rw [hport] at hl hdn
    rcases hq with rfl | rfl
    · change 0 = (a.left.getLastD 0 + u.low) / 10 at hl
      change 6 = (a.left.getLastD 0 + 0) % 10 at hdn
      omega
    · change 1 = (a.left.getLastD 0 + u.low) / 10 at hl
      change 3 = (a.left.getLastD 0 + 1) % 10 at hdn
      omega
  change 0 < (a.left.reverse.takeWhile (fun x => decide (x = q))).length
  rw [hx, hlast, List.reverse_concat]
  simp only [List.takeWhile, decide_true, List.length_cons]
  omega

private theorem scalar_phases
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∀ j, j ≤ p → (f j).motif = [6] ∨ (f j).motif = [12] := by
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

private theorem returned_scalar_growth_phase
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hscalar : ∀ j, j ≤ p →
      (f j).motif = [6] ∨ (f j).motif = [12]) :
    ∃ j, ∃ hj : j < p, (e j hj).overflow = 1 := by
  have hne : (f 0).motif ≠ [] := by
    rcases hscalar 0 (by omega) with h6 | h12 <;> simp_all
  have hR : (f p).right.length = (f 0).right.length :=
    congrArg (fun a : Frame => a.right.length) hreturn
  obtain ⟨j, hj, hstrict⟩ :=
    returned_right_resource_increases p hp f e hreturn hne
      (fun r => (f r).right.length) hR
  by_cases hone : (e j hj).overflow = 1
  · exact ⟨j, hj, hone⟩
  · have hz : (e j hj).overflow = 0 := by
      have hb := (e j hj).start_valid
      omega
    have hr := returning_cycle_rigid_left p f e hreturn j hj
    have hm : (f (j+1)).motif.length = 1 := by
      rcases hscalar (j+1) (by omega) with hh | hh <;>
        simp only [hh, List.length_cons, List.length_nil]
    have hn : (f (j+1)).motif ≠ [] := by
      intro hnil
      rw [hnil] at hm
      simp only [List.length_nil] at hm
      omega
    have hleft := hr.2.2.1 hn
    have hadd : (e j hj).added = (e j hj).rightAdded := by
      have hs := (e j hj).added_split
      omega
    have ho := path_overflow (e j hj).prefixPath
    change (e j hj).port.overflow = (e j hj).overflow at ho
    have hf := (path_overflow (e j hj).suffix).trans ho
    rw [hz] at hf
    have hx : terminalExtra (e j hj).finish (f j).center = none := by
      simp only [terminalExtra, hf, if_pos rfl, ite_true]
    have hb := edge_total_budget (e j hj)
    rw [hm, Nat.one_mul, hadd, hx] at hb
    simp only [Option.toList_none, List.length_nil, Nat.add_zero] at hb
    have hl := hr.1
    omega

/-- Positive original left stock at every phase, without a nonzero-defect premise. -/
theorem returned_scalar_left_stock_pos
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∀ j, j ≤ p →
      0 < leftStock ((f j).motif.getD 0 0) (f j).left := by
  have hm := scalar_phases p f e hinitial
  let q : Nat → Nat := fun j => (f j).motif.getD 0 0
  let K : Nat → Nat := fun j => leftStock (q j) (f j).left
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
  have hzero_step : ∀ j (hj : j < p), K j = 0 →
      (e j hj).overflow = 0 ∧ K (j+1) = 0 := by
    intro j hj hzero
    have hnot : (e j hj).overflow ≠ 1 := by
      intro hg
      have hs := scalar_growth_left_stock_pos (e j hj)
        (q j) (hq j (by omega)) (hmq j (by omega)) hg
      change 0 < K j at hs
      omega
    have hf : (e j hj).overflow = 0 := by
      have hb := (e j hj).start_valid
      omega
    have hn := edge_scalar_target (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega))
    have hnext := congrArg (fun xs : List Nat => xs.getD 0 0) hn
    change q (j+1) = 18-q j at hnext
    have hKn : K (j+1) = leftStock (18-q j) (f (j+1)).left := by
      change leftStock (q (j+1)) (f (j+1)).left =
        leftStock (18-q j) (f (j+1)).left
      rw [hnext]
    have hloss := returned_scalar_flat_loss p f e hreturn j hj
      (q j) (hq j (by omega)) (hmq j (by omega)) hf
    change leftStock (18-q j) (f (j+1)).left ≤ K j ∧
      K j ≤ leftStock (18-q j) (f (j+1)).left + 1 at hloss
    rw [← hKn] at hloss
    exact ⟨hf, by omega⟩
  have hforward : ∀ d a, a+d ≤ p → K a = 0 → K (a+d) = 0 := by
    intro d
    induction d with
    | zero =>
      intro a ha hz
      simpa only [Nat.add_zero] using hz
    | succ d ih =>
      intro a ha hz
      have hprev := ih a (by omega) hz
      have hnext := (hzero_step (a+d) (by omega) hprev).2
      have hi : a+(d+1) = (a+d)+1 := by omega
      simpa only [hi] using hnext
  have hKreturn : K p = K 0 := by
    change leftStock ((f p).motif.getD 0 0) (f p).left =
      leftStock ((f 0).motif.getD 0 0) (f 0).left
    rw [hreturn]
  obtain ⟨g, hg, hGrowth⟩ := returned_scalar_growth_phase p hp f e hreturn hm
  intro r hr
  change 0 < K r
  by_cases hpos : 0 < K r
  · exact hpos
  · have hz : K r = 0 := by omega
    have hEnd : K p = 0 := by
      have h := hforward (p-r) r (by omega) hz
      have hi : r+(p-r) = p := by omega
      simpa only [hi] using h
    rw [hKreturn] at hEnd
    have hGzero : K g = 0 := by
      have h := hforward g 0 (by omega) hEnd
      simpa only [Nat.zero_add] using h
    have hFlat := (hzero_step g hg hGzero).1
    omega

/-- Literal final scalar, retaining the exact original left cap. -/
theorem returned_scalar_left_last
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∀ j, j ≤ p →
      (f j).left = (f j).left.dropLast ++ (f j).motif := by
  intro j hj
  let q : Nat := (f j).motif.getD 0 0
  have hpos := returned_scalar_left_stock_pos p hp f e hreturn hinitial j hj
  have hne : (f j).left ≠ [] := by
    intro hn
    rw [hn] at hpos
    change 0 < 0 at hpos
    omega
  have hx := last_decompose (f j).left hne
  have hlast : (f j).left.getLastD 0 = q := by
    by_cases he : (f j).left.getLastD 0 = q
    · exact he
    · have hd : decide ((f j).left.getLastD 0 = q) = false :=
        decide_eq_false he
      change 0 < ((f j).left.reverse.takeWhile
        (fun x => decide (x = q))).length at hpos
      rw [hx, List.reverse_concat] at hpos
      simp only [List.takeWhile, hd, List.length_nil] at hpos
      omega
  have hm := scalar_phases p f e hinitial j hj
  have hmotif : (f j).motif = [q] := by
    change (f j).motif = [(f j).motif.getD 0 0]
    rcases hm with hh | hh <;> rw [hh] <;> rfl
  rw [hlast, ← hmotif] at hx
  exact hx

#print axioms P196.OriginalMotifScalarLeftStockPositive.leftStock
#print axioms P196.OriginalMotifScalarLeftStockPositive.scalar_growth_left_stock_pos
#print axioms P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_stock_pos
#print axioms P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_last
end P196.OriginalMotifScalarLeftStockPositive
