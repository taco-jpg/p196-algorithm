import P196.OriginalMotifScalarRightStockPositive

/-!
Two literal right-cap prefix classes cannot occur on a positive complete
nonzero-defect scalar-six/twelve return. The local statement keeps the
original complete edge, its exact right layout and positive target stock.
It derives a growth step, zero right gain, and the alternating prefix.

The seven scalar/path adapters below are copied literally from qualified
ScalarRightBirthSign6e1 and ScalarRightStockPositive7b09. The finite-return
argument uses the admitted all-phase stock positivity and strict original
right-resource theorem directly. Arbitrary residual tails, true centers,
left caps and the original carry calendar remain explicit.
SOURCE_ONLY_UNCOMPILED. No returned-cycle existence or global scalar
exclusion is inferred.
-/
namespace P196.OriginalMotifScalarTwoPrefixObstruction

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifStrictRightResource
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarRightStockPositive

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

private theorem edge_scalar_port {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    e.port = scalarPort e.overflow q := by
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  have hl := initial_path_low e.prefixPath
  have ho := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at ho
  exact (scalar_loop_state hp hq hl ho).1

private theorem suffix_two
    {s t : State} {q r : Nat} {R ys : List Nat}
    (hp : PairPath s (q :: r :: R) ys t) :
    ∃ u v : State, ∃ zs : List Nat,
      Transition s q u ∧ Transition u r v ∧
      PairPath v R zs t ∧
      ys = emit s q u.high :: emit u r v.high :: zs := by
  cases hp with
  | cons he ht =>
    cases ht with
    | cons he' ht' => exact ⟨_, _, _, he, he', ht', rfl⟩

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

private theorem six_prefix_step
    {a b : Frame} (e : MotifEdge a b)
    (hm : a.motif = [6]) (r : Nat) (hr : r = 10 ∨ r = 11)
    (R : List Nat) (hR : a.right = 6 :: r :: R)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [12] e.rightAdded ++ b.right)
    (hPositive : 0 < frontStock 12 b.right) :
    e.overflow = 1 ∧ e.rightAdded = 0 ∧
      ∃ B : List Nat, b.right = 12 :: (r-3) :: B := by
  obtain ⟨B, hB⟩ := frontStock_pos_head hPositive
  have hp : PairPath e.port (6 :: r :: R) e.outRight e.finish := by
    simpa only [hR] using e.suffix
  obtain ⟨u, v, zs, he, he', ht, hy⟩ := suffix_two hp
  have hall :
      (emit e.port 6 u.high :: emit u r v.high :: zs) ++
          (terminalExtra e.finish a.center).toList =
        motifPower [12] e.rightAdded ++ (12 :: B) := by
    simpa only [hy, hB] using hLayout
  have hfirst := (two_output_layout 12
    (emit e.port 6 u.high) (emit u r v.high) e.rightAdded
    zs (terminalExtra e.finish a.center).toList B hall).1
  have hport := edge_scalar_port e 6 (Or.inl rfl) hm
  have hv := he'.2.2.1
  have hc := he'.2.2.2.1
  have hd : (r + v.high) / 10 = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have huh : u.high = 1 := by omega
  have hnflat : e.overflow ≠ 0 := by
    intro hz
    have hwrong : emit e.port 6 u.high = 13 := by
      rw [hport, hz, huh] <;> decide
    omega
  have hGrowth : e.overflow = 1 := by
    have hb := e.start_valid
    omega
  have hu : u = (⟨1, 0, 1, 7, true⟩ : State) := by
    calc
      u = nextState e.port 6 u.high := he.2.2.2.2
      _ = (⟨1, 0, 1, 7, true⟩ : State) := by
        rw [hport, hGrowth, huh] <;> decide
  have hsecond : emit u r v.high = r-3 := by
    rw [hu]
    change (r + 0) % 10 + 7 = r-3
    rcases hr with rfl | rfl <;> decide
  have hneq : emit u r v.high ≠ 12 := by
    rw [hsecond]
    omega
  have hgain : e.rightAdded = 0 :=
    (two_output_layout 12 (emit e.port 6 u.high)
      (emit u r v.high) e.rightAdded zs
      (terminalExtra e.finish a.center).toList B hall).2 hneq
  refine ⟨hGrowth, hgain, zs ++ (terminalExtra e.finish a.center).toList, ?_⟩
  have hout := hLayout
  rw [hy, hgain] at hout
  simp only [motifPower, List.nil_append, List.cons_append,
    hfirst, hsecond] at hout
  exact hout.symm

private theorem twelve_prefix_step
    {a b : Frame} (e : MotifEdge a b)
    (hm : a.motif = [12]) (r : Nat) (hr : r = 7 ∨ r = 8)
    (R : List Nat) (hR : a.right = 12 :: r :: R)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [6] e.rightAdded ++ b.right)
    (hPositive : 0 < frontStock 6 b.right) :
    e.overflow = 1 ∧ e.rightAdded = 0 ∧
      ∃ B : List Nat, b.right = 6 :: (r+3) :: B := by
  obtain ⟨B, hB⟩ := frontStock_pos_head hPositive
  have hp : PairPath e.port (12 :: r :: R) e.outRight e.finish := by
    simpa only [hR] using e.suffix
  obtain ⟨u, v, zs, he, he', ht, hy⟩ := suffix_two hp
  have hall :
      (emit e.port 12 u.high :: emit u r v.high :: zs) ++
          (terminalExtra e.finish a.center).toList =
        motifPower [6] e.rightAdded ++ (6 :: B) := by
    simpa only [hy, hB] using hLayout
  have hfirst := (two_output_layout 6
    (emit e.port 12 u.high) (emit u r v.high) e.rightAdded
    zs (terminalExtra e.finish a.center).toList B hall).1
  have hport := edge_scalar_port e 12 (Or.inr rfl) hm
  have hv := he'.2.2.1
  have hc := he'.2.2.2.1
  have hd : (r + v.high) / 10 = 0 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have huh : u.high = 0 := by omega
  have hnflat : e.overflow ≠ 0 := by
    intro hz
    have hwrong : emit e.port 12 u.high = 5 := by
      rw [hport, hz, huh] <;> decide
    omega
  have hGrowth : e.overflow = 1 := by
    have hb := e.start_valid
    omega
  have hu : u = (⟨1, 1, 0, 2, true⟩ : State) := by
    calc
      u = nextState e.port 12 u.high := he.2.2.2.2
      _ = (⟨1, 1, 0, 2, true⟩ : State) := by
        rw [hport, hGrowth, huh] <;> decide
  have hsecond : emit u r v.high = r+3 := by
    rw [hu]
    change (r + 1) % 10 + 2 = r+3
    rcases hr with rfl | rfl <;> decide
  have hneq : emit u r v.high ≠ 6 := by
    rw [hsecond]
    omega
  have hgain : e.rightAdded = 0 :=
    (two_output_layout 6 (emit e.port 12 u.high)
      (emit u r v.high) e.rightAdded zs
      (terminalExtra e.finish a.center).toList B hall).2 hneq
  refine ⟨hGrowth, hgain, zs ++ (terminalExtra e.finish a.center).toList, ?_⟩
  have hout := hLayout
  rw [hy, hgain] at hout
  simp only [motifPower, List.nil_append, List.cons_append,
    hfirst, hsecond] at hout
  exact hout.symm

/-- The two alternating scalar right-cap prefix classes, with arbitrary tails. -/
def ScalarTwoPrefix (a : Frame) : Prop :=
  (a.motif = [6] ∧ ∃ r : Nat, ∃ R : List Nat,
    (r = 10 ∨ r = 11) ∧ a.right = 6 :: r :: R) ∨
  (a.motif = [12] ∧ ∃ r : Nat, ∃ R : List Nat,
    (r = 7 ∨ r = 8) ∧ a.right = 12 :: r :: R)

/-- Positive target stock forbids the flat exit from these prefixes.
The complete original edge must grow with zero right gain and retain
the alternating prefix class. -/
theorem scalar_two_prefix_step
    {a b : Frame} (e : MotifEdge a b)
    (hPrefix : ScalarTwoPrefix a)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower b.motif e.rightAdded ++ b.right)
    (hPositive : 0 < frontStock (b.motif.getD 0 0) b.right) :
    e.overflow = 1 ∧ e.rightAdded = 0 ∧ ScalarTwoPrefix b := by
  rcases hPrefix with ⟨hm, r, R, hr, hR⟩ | ⟨hm, r, R, hr, hR⟩
  · have htarget : b.motif = [12] :=
      edge_scalar_target e 6 (Or.inl rfl) hm
    have hl : e.outRight ++ (terminalExtra e.finish a.center).toList =
        motifPower [12] e.rightAdded ++ b.right := by
      simpa only [htarget] using hLayout
    have hp : 0 < frontStock 12 b.right := by
      simpa only [htarget] using hPositive
    obtain ⟨hg, hz, B, hB⟩ := six_prefix_step e hm r hr R hR hl hp
    have hr' : r-3 = 7 ∨ r-3 = 8 := by omega
    exact ⟨hg, hz, Or.inr ⟨htarget, r-3, B, hr', hB⟩⟩
  · have htarget : b.motif = [6] :=
      edge_scalar_target e 12 (Or.inr rfl) hm
    have hl : e.outRight ++ (terminalExtra e.finish a.center).toList =
        motifPower [6] e.rightAdded ++ b.right := by
      simpa only [htarget] using hLayout
    have hp : 0 < frontStock 6 b.right := by
      simpa only [htarget] using hPositive
    obtain ⟨hg, hz, B, hB⟩ := twelve_prefix_step e hm r hr R hR hl hp
    have hr' : r+3 = 10 ∨ r+3 = 11 := by omega
    exact ⟨hg, hz, Or.inl ⟨htarget, r+3, B, hr', hB⟩⟩

/-- No phase of a positive complete nonzero-defect scalar return can
have either alternating two-cell right prefix. The proof uses literal
full Frame return to wrap the prefix, and the original positive total
right-resource endpoint to contradict zero right gain at every phase. -/
theorem returned_scalar_no_two_prefix
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∀ j, j ≤ p → ¬ ScalarTwoPrefix (f j) := by
  have hpositive :=
    returned_scalar_right_stock_pos p hp f e hreturn hinitial hNonzero
  have hstep : ∀ j, ∀ hj : j < p, ScalarTwoPrefix (f j) →
      (e j hj).rightAdded = 0 ∧ ScalarTwoPrefix (f (j+1)) := by
    intro j hj hpre
    have hrigid := returning_cycle_rigid_left p f e hreturn j hj
    have hlocal := scalar_two_prefix_step (e j hj) hpre
      hrigid.2.2.2.2 (hpositive (j+1) (by omega))
    exact ⟨hlocal.2.1, hlocal.2.2⟩
  have hforward : ∀ d a, a+d ≤ p → ScalarTwoPrefix (f a) →
      ScalarTwoPrefix (f (a+d)) := by
    intro d
    induction d with
    | zero =>
      intro a ha hpre
      simpa only [Nat.add_zero] using hpre
    | succ d ih =>
      intro a ha hpre
      have hprev := ih a (by omega) hpre
      have hnext := (hstep (a+d) (by omega) hprev).2
      have hi : a + (d+1) = (a+d)+1 := by omega
      simpa only [hi] using hnext
  have hne : (f 0).motif ≠ [] := by
    rcases hinitial with h6 | h12
    · rw [h6]
      intro hnil
      cases hnil
    · rw [h12]
      intro hnil
      cases hnil
  obtain ⟨g, hg, hgain⟩ :=
    returned_right_resource_increases p hp f e hreturn hne
      (fun _ => 0) rfl
  intro r hr hpre
  have hend : ScalarTwoPrefix (f p) := by
    have hh := hforward (p-r) r (by omega) hpre
    have hi : r + (p-r) = p := by omega
    simpa only [hi] using hh
  have hzero : ScalarTwoPrefix (f 0) := by
    simpa only [hreturn] using hend
  have hat : ScalarTwoPrefix (f g) := by
    have hh := hforward g 0 (by omega) hzero
    simpa only [Nat.zero_add] using hh
  have hnogain := (hstep g hg hat).1
  change 0 < (e g hg).rightAdded + 0 at hgain
  omega

#print axioms P196.OriginalMotifScalarTwoPrefixObstruction.ScalarTwoPrefix
#print axioms P196.OriginalMotifScalarTwoPrefixObstruction.scalar_two_prefix_step
#print axioms P196.OriginalMotifScalarTwoPrefixObstruction.returned_scalar_no_two_prefix

end P196.OriginalMotifScalarTwoPrefixObstruction
