import P196.OriginalMotifScalarMinimumStockReset

/-!
A supplied positive nonzero scalar-six/twelve full Frame return admits
a uniform right-stock normalization with minimum exactly one.
The same d cells are removed at every phase, where d is one less than
an attained positive minimum. A following literal scalar coefficient
forces the actual cut high carry to reset. Full end-high trace agreement
then reconstructs every original edge with the same boundary fields
and gains. Complete entry words are preserved by exponent shift k+d.

The minimum-stock parent remains source-only pending its first compiler
entry. This module uses its public witness directly. Twenty-two private
adapters are literal copies from that reviewed parent, retaining its
accepted donor credits, and two word-shift adapters are literal qualified
RightPadding copies. The reset record construction and strict-cut
argument are explicit adaptations of the same complete cut proof.
SOURCE_ONLY_UNCOMPILED. No cycle existence or exclusion is claimed.
-/
namespace P196.OriginalMotifScalarMinimumStockNormalization

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarRightStockPositive
open P196.OriginalMotifRightPadding
open P196.OriginalMotifScalarMinimumStockReset

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private def Trace (B : List Nat) (p : Nat → State) : Prop :=
  ∀ i, i < B.length → Transition (p i) (B.getD i 0) (p (i+1))

private theorem trace_high_mono_back (B : List Nat) (p r : Nat → State)
    (hp : Trace B p) (hr : Trace B r)
    (he : (p B.length).high ≤ (r B.length).high) :
    ∀ d, d ≤ B.length →
      (p (B.length-d)).high ≤ (r (B.length-d)).high := by
  intro d
  induction d with
  | zero => simpa only [Nat.sub_zero] using (fun _ : 0 ≤ B.length => he)
  | succ d ih =>
    intro hd
    have h := ih (by omega)
    let i := B.length-(d+1)
    have hi : i < B.length := by dsimp [i]; omega
    have hs : i+1 = B.length-d := by dsimp [i]; omega
    have a := (hp i hi).2.2.2.1
    have b := (hr i hi).2.2.2.1
    rw [hs] at a b
    change (p i).high ≤ (r i).high
    omega

private theorem trace_high_mono (B : List Nat) (p r : Nat → State)
    (hp : Trace B p) (hr : Trace B r)
    (he : (p B.length).high ≤ (r B.length).high)
    (i : Nat) (hi : i ≤ B.length) :
    (p i).high ≤ (r i).high := by
  have h := trace_high_mono_back B p r hp hr he (B.length-i) (by omega)
  rwa [show B.length-(B.length-i) = i by omega] at h

private theorem trace_agree (B : List Nat) (p r : Nat → State)
    (hp : Trace B p) (hr : Trace B r)
    (h0 : p 0 = r 0)
    (he : (p B.length).high = (r B.length).high) :
    ∀ i, i ≤ B.length → p i = r i := by
  have hh : ∀ i, i ≤ B.length → (p i).high = (r i).high := by
    intro i hi
    exact Nat.le_antisymm
      (trace_high_mono B p r hp hr (Nat.le_of_eq he) i hi)
      (trace_high_mono B r p hr hp (Nat.le_of_eq he.symm) i hi)
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    have a := (hp i (by omega)).2.2.2.2
    have b := (hr i (by omega)).2.2.2.2
    rw [ih (by omega), hh (i+1) hi] at a
    exact a.trans b.symm

private theorem path_append {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    ∀ {u : State} {zs ws : List Nat}, PairPath t zs ws u →
      PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction hp with
  | nil s =>
      intro u zs ws hq
      exact hq
  | cons he ht ih =>
      intro u zs ws hq
      exact PairPath.cons he (ih hq)

private theorem loop_power {s : State} {B C : List Nat}
    (h : PairPath s B C s) (n : Nat) :
    PairPath s (motifPower B n) (motifPower C n) s := by
  induction n with
  | zero => exact PairPath.nil s
  | succ n ih => exact path_append h ih

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    simp only [motifPower, List.length_append, ih, Nat.mul_succ]
    omega

private theorem pairPath_same_end_high
    {B X Y : List Nat} {s t u : State}
    (hp : PairPath s B X t) (hr : PairPath s B Y u)
    (he : t.high = u.high) :
    t = u ∧ X = Y := by
  obtain ⟨p, hp0, hpEnd, hpTrace, hX⟩ := hp.realization
  obtain ⟨r, hr0, hrEnd, hrTrace, hY⟩ := hr.realization
  have hend : (p B.length).high = (r B.length).high := by
    rw [hpEnd, hrEnd]
    exact he
  have hagree := trace_agree B p r hpTrace hrTrace
    (hp0.trans hr0.symm) hend
  refine ⟨?_, ?_⟩
  · exact hpEnd.symm.trans
      ((hagree B.length (Nat.le_refl _)).trans hrEnd)
  · rw [hX, hY]
    apply congrArg List.ofFn
    funext i
    rw [hagree i.val (Nat.le_of_lt i.isLt),
      hagree (i.val + 1) (by omega)]

private theorem power_append (B : List Nat) (m n : Nat) :
    motifPower B m ++ motifPower B n = motifPower B (m + n) := by
  induction m with
  | zero => simp only [motifPower, List.nil_append, Nat.zero_add]
  | succ m ih =>
      rw [motifPower, List.append_assoc, ih]
      simpa only [Nat.succ_add] using
        (show B ++ motifPower B (m + n) =
          motifPower B ((m + n) + 1) from rfl)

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

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem stock_prefix (q m : Nat) (xs : List Nat)
    (hm : m ≤ frontStock q xs) :
    xs = motifPower [q] m ++ xs.drop m := by
  induction m generalizing xs with
  | zero => rfl
  | succ m ih =>
    cases xs with
    | nil =>
      change m+1 ≤ 0 at hm
      omega
    | cons r rs =>
      by_cases hr : r = q
      · subst r
        have htail : m ≤ frontStock q rs := by
          simp only [frontStock, if_pos rfl, ite_true] at hm
          omega
        have h := ih rs htail
        change q :: rs = q :: (motifPower [q] m ++ rs.drop m)
        exact congrArg (List.cons q) h
      · have hz : frontStock q (r :: rs) = 0 := by
          simp only [frontStock, if_neg hr]
        rw [hz] at hm
        omega

private theorem positive_stock_head (q : Nat) (xs : List Nat)
    (hpos : 0 < frontStock q xs) :
    ∃ R : List Nat, xs = q :: R := by
  cases xs with
  | nil =>
    change 0 < 0 at hpos
    omega
  | cons r rs =>
    by_cases hr : r = q
    · exact ⟨rs, by rw [hr]⟩
    · simp only [frontStock, if_neg hr] at hpos
      omega

private theorem equal_prefixes (A B X Y : List Nat)
    (he : A ++ B = X ++ Y) (hl : A.length = X.length) :
    A = X := by
  induction A generalizing X with
  | nil =>
    cases X with
    | nil => rfl
    | cons x X =>
      change 0 = X.length + 1 at hl
      omega
  | cons a A ih =>
    cases X with
    | nil =>
      change A.length + 1 = 0 at hl
      omega
    | cons x X =>
      change a :: (A ++ B) = x :: (X ++ Y) at he
      have hc := List.cons.inj he
      have hlen : A.length = X.length := by
        change A.length + 1 = X.length + 1 at hl
        omega
      have htail : A = X := ih X hc.2 hlen
      rw [hc.1, htail]

private theorem scalar_stock_cut {a b : Frame} (e : MotifEdge a b)
    (q m : Nat) (ha : a.motif = [q]) (hb : b.motif = [18-q])
    (hbridge : e.bridge = [])
    (hma : m ≤ frontStock q a.right)
    (hmb : m ≤ frontStock (18-q) b.right) :
    ∃ u : State, ∃ Y : List Nat,
      a.right = motifPower [q] m ++ a.right.drop m ∧
      e.outRight = motifPower [18-q] m ++ Y ∧
      PairPath e.port (motifPower [q] m) (motifPower [18-q] m) u ∧
      PairPath u (a.right.drop m) Y e.finish ∧
      Y ++ (terminalExtra e.finish a.center).toList =
        motifPower [18-q] e.rightAdded ++ b.right.drop m := by
  have hA := stock_prefix q m a.right hma
  have hB := stock_prefix (18-q) m b.right hmb
  have hpath : PairPath e.port
      (motifPower [q] m ++ a.right.drop m) e.outRight e.finish := by
    exact Eq.mp
      (congrArg (fun R : List Nat => PairPath e.port R e.outRight e.finish) hA)
      e.suffix
  obtain ⟨u, X, Y, hXY, hpre, htail⟩ :=
    P196.OriginalMotifSquare.pairPath_split hpath
  have hout :
      e.outRight ++ (terminalExtra e.finish a.center).toList =
        motifPower [18-q] e.rightAdded ++ b.right := by
    simpa only [hbridge, List.nil_append, hb] using e.right_layout
  have hcomm :
      motifPower [18-q] e.rightAdded ++ motifPower [18-q] m =
        motifPower [18-q] m ++ motifPower [18-q] e.rightAdded := by
    calc
      motifPower [18-q] e.rightAdded ++ motifPower [18-q] m =
          motifPower [18-q] (e.rightAdded + m) :=
        power_append [18-q] e.rightAdded m
      _ = motifPower [18-q] (m + e.rightAdded) :=
        congrArg (motifPower [18-q]) (Nat.add_comm e.rightAdded m)
      _ = motifPower [18-q] m ++ motifPower [18-q] e.rightAdded :=
        (power_append [18-q] m e.rightAdded).symm
  have hwhole :
      X ++ (Y ++ (terminalExtra e.finish a.center).toList) =
        motifPower [18-q] m ++
          (motifPower [18-q] e.rightAdded ++ b.right.drop m) := by
    calc
      X ++ (Y ++ (terminalExtra e.finish a.center).toList) =
          (X ++ Y) ++ (terminalExtra e.finish a.center).toList :=
        (List.append_assoc _ _ _).symm
      _ = e.outRight ++ (terminalExtra e.finish a.center).toList := by
        rw [← hXY]
      _ = motifPower [18-q] e.rightAdded ++ b.right := hout
      _ = motifPower [18-q] e.rightAdded ++
          (motifPower [18-q] m ++ b.right.drop m) :=
        congrArg (fun R : List Nat => motifPower [18-q] e.rightAdded ++ R) hB
      _ = (motifPower [18-q] e.rightAdded ++
          motifPower [18-q] m) ++ b.right.drop m :=
        (List.append_assoc _ _ _).symm
      _ = (motifPower [18-q] m ++
          motifPower [18-q] e.rightAdded) ++ b.right.drop m := by rw [hcomm]
      _ = motifPower [18-q] m ++
          (motifPower [18-q] e.rightAdded ++ b.right.drop m) :=
        List.append_assoc _ _ _
  have hlen : X.length = (motifPower [18-q] m).length := by
    have h := path_length hpre
    rw [power_length] at h ⊢
    change X.length = 1*m at h
    change X.length = 1*m
    exact h
  have hX : X = motifPower [18-q] m :=
    equal_prefixes X (Y ++ (terminalExtra e.finish a.center).toList)
      (motifPower [18-q] m)
      (motifPower [18-q] e.rightAdded ++ b.right.drop m) hwhole hlen
  have hshort :
      Y ++ (terminalExtra e.finish a.center).toList =
        motifPower [18-q] e.rightAdded ++ b.right.drop m := by
    apply List.append_cancel_left (as := motifPower [18-q] m)
    simpa only [hX] using hwhole
  refine ⟨u, Y, hA, ?_, ?_, htail, hshort⟩
  · simpa only [hX] using hXY
  · simpa only [hX] using hpre

private def rightDrop (a : Frame) (m : Nat) : Frame :=
  ⟨a.left, a.motif, a.right.drop m, a.center⟩

private theorem prepend_zero_defect (a : Frame) (m : Nat)
    (hz : centralDefect a = 0) :
    centralDefect
      (⟨a.left, a.motif, motifPower a.motif m ++ a.right, a.center⟩ : Frame) = 0 := by
  induction m with
  | zero =>
    simpa only [motifPower, List.nil_append] using hz
  | succ m ih =>
    let b : Frame :=
      ⟨a.left, a.motif, motifPower a.motif m ++ a.right, a.center⟩
    have hb : centralDefect b = 0 := ih
    have h := centralDefect_rightPad b
    rw [hb, Int.mul_zero] at h
    simpa only [rightPad, b, motifPower, List.append_assoc] using h

private theorem motifPower_add (B : List Nat) (m n : Nat) :
    motifPower B (m + n) = motifPower B m ++ motifPower B n := by
  induction m with
  | zero => simp [motifPower]
  | succ m ih =>
    simpa only [Nat.succ_add, motifPower, List.append_assoc] using
      congrArg (fun xs : List Nat => B ++ xs) ih

private theorem right_shift_word (f : Frame) (q : Nat) (R0 : List Nat)
    (hR : f.right = motifPower f.motif q ++ R0) (k : Nat) :
    f.word k =
      (⟨f.left, f.motif, R0, f.center⟩ : Frame).word (k + q) := by
  change (⟨(f.left ++ motifPower f.motif (k + 1)) ++ f.right,
      f.center⟩ : Word) =
    ⟨(f.left ++ motifPower f.motif ((k + q) + 1)) ++ R0, f.center⟩
  apply congrArg (fun xs : List Nat => (⟨xs, f.center⟩ : Word))
  rw [hR]
  have hn : (k + 1) + q = (k + q) + 1 := by omega
  calc
    (f.left ++ motifPower f.motif (k + 1)) ++
        (motifPower f.motif q ++ R0) =
      (f.left ++ (motifPower f.motif (k + 1) ++
        motifPower f.motif q)) ++ R0 := by
          simp only [List.append_assoc]
    _ = (f.left ++ motifPower f.motif ((k + 1) + q)) ++ R0 := by
      rw [← motifPower_add]
    _ = (f.left ++ motifPower f.motif ((k + q) + 1)) ++ R0 := by
      rw [hn]

private def SameBoundary (d : Nat) {a b A B : Frame}
    (v : MotifEdge A B) (e : MotifEdge a b) : Prop :=
  v.overflow = e.overflow ∧ v.port = e.port ∧ v.finish = e.finish ∧
  v.outLeft = e.outLeft ∧ v.outMotif = e.outMotif ∧
  v.bridge = e.bridge ∧ v.added = e.added ∧
  v.leftAdded = e.leftAdded ∧ v.rightAdded = e.rightAdded ∧
  e.outRight = motifPower b.motif d ++ v.outRight

private def resetCutEdge {a b : Frame} (e : MotifEdge a b)
    (q d : Nat) (ha : a.motif = [q]) (hb : b.motif = [18-q])
    (hbridge : e.bridge = [])
    (u : State) (Y : List Nat)
    (hpre : PairPath e.port (motifPower [q] d)
      (motifPower [18-q] d) u)
    (htail : PairPath u (a.right.drop d) Y e.finish)
    (hshort : Y ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] e.rightAdded ++ b.right.drop d)
    (hreset : u.high = e.port.high) :
    MotifEdge (rightDrop a d) (rightDrop b d) := by
  have hlo : PairPath e.port (motifPower [q] d)
      (motifPower e.outMotif d) e.port := by
    simpa only [ha] using loop_power e.loop d
  have hstate : u = e.port := (pairPath_same_end_high hpre hlo hreset).1
  have hsuf : PairPath e.port (a.right.drop d) Y e.finish := by
    simpa only [hstate] using htail
  exact {
    overflow := e.overflow
    port := e.port
    finish := e.finish
    outLeft := e.outLeft
    outMotif := e.outMotif
    outRight := Y
    bridge := e.bridge
    added := e.added
    leftAdded := e.leftAdded
    rightAdded := e.rightAdded
    added_split := e.added_split
    start_valid := e.start_valid
    prefixPath := e.prefixPath
    loop := e.loop
    suffix := hsuf
    terminal := e.terminal
    left_layout := e.left_layout
    bridge_layout := e.bridge_layout
    right_layout := by
      simpa only [rightDrop, hbridge, List.nil_append, hb] using hshort
    center_layout := e.center_layout }

private theorem strict_stock_cut_reset {a b : Frame} (e : MotifEdge a b)
    (q d : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (hstrict : d < frontStock q a.right)
    (u : State) (Y : List Nat)
    (hA : a.right = motifPower [q] d ++ a.right.drop d)
    (htail : PairPath u (a.right.drop d) Y e.finish) :
    u.high = e.port.high := by
  have hstock : frontStock q a.right =
      d + frontStock q (a.right.drop d) := by
    calc
      frontStock q a.right =
          frontStock q (motifPower [q] d ++ a.right.drop d) :=
        congrArg (frontStock q) hA
      _ = d + frontStock q (a.right.drop d) :=
        front_power q d (a.right.drop d)
  have htailpos : 0 < frontStock q (a.right.drop d) := by omega
  obtain ⟨R, hR⟩ := positive_stock_head q (a.right.drop d) htailpos
  have hpath : PairPath u (q :: R) Y e.finish := by
    simpa only [hR] using htail
  obtain ⟨v, he⟩ := head_transition hpath
  have hhigh := he.2.2.2.1
  have hv := he.2.2.1
  have hu : u.high = q / 10 := by
    rcases hq with h6 | h12
    · rw [h6] at hhigh ⊢
      omega
    · rw [h12] at hhigh ⊢
      omega
  have hport := (edge_scalar_carries e q hq hm).2
  exact hu.trans hport.symm

/-- Uniform removal of one less than the attained positive minimum
right stock preserves the complete original scalar return and all gains.
The normalized path has positive stock everywhere and stock exactly one
at an actual phase before the returned endpoint. -/
theorem returned_scalar_minimum_stock_one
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
      ∃ r : Nat, r < p ∧
        frontStock ((F r).motif.getD 0 0) (F r).right = 1 := by
  classical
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
  obtain ⟨m, hmpos, hmin, r, hr, qr, ur, Yr, hqr, hmr, hKr, hrest⟩ :=
    returned_scalar_minimum_stock_nonreset p hp f e hreturn hinitial hNonzero
  let d : Nat := m - 1
  have hmd : m = d + 1 := by dsimp [d]; omega
  have hstrict : ∀ j, j ≤ p → d < frontStock (q j) (f j).right := by
    intro j hj
    have h := hmin j hj
    change m ≤ frontStock (q j) (f j).right at h
    omega
  let F : Nat → Frame := fun j => rightDrop (f j) d
  have hedges : ∀ j, ∀ hj : j < p,
      Nonempty {v : MotifEdge (F j) (F (j+1)) // SameBoundary d v (e j hj)} := by
    intro j hj
    have hqj := hq j (by omega)
    have hmotif := hmq j (by omega)
    have htarget := edge_scalar_target (e j hj) (q j) hqj hmotif
    have hrigid := returning_cycle_rigid_left p f e hreturn j hj
    have hma : d ≤ frontStock (q j) (f j).right :=
      Nat.le_of_lt (hstrict j (by omega))
    have hmb : d ≤ frontStock (18-q j) (f (j+1)).right := by
      have h := Nat.le_of_lt (hstrict (j+1) (by omega))
      simpa only [hnext j hj] using h
    obtain ⟨u, Y, hA, hOut, hPre, hTail, hShort⟩ :=
      scalar_stock_cut (e j hj) (q j) d hmotif htarget hrigid.2.1 hma hmb
    have hreset := strict_stock_cut_reset (e j hj) (q j) d hqj hmotif
      (hstrict j (by omega)) u Y hA hTail
    let v := resetCutEdge (e j hj) (q j) d hmotif htarget
      hrigid.2.1 u Y hPre hTail hShort hreset
    refine ⟨⟨v, ?_⟩⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    change (e j hj).outRight = motifPower (f (j+1)).motif d ++ Y
    simpa only [htarget] using hOut
  let E : ∀ j, j < p → MotifEdge (F j) (F (j+1)) :=
    fun j hj => (Classical.choice (hedges j hj)).val
  have hreturnF : F p = F 0 :=
    congrArg (fun a : Frame => rightDrop a d) hreturn
  have hnonzeroF : centralDefect (F 0) ≠ 0 := by
    intro hz
    have h := prepend_zero_defect (F 0) d hz
    have hA := stock_prefix (q 0) d (f 0).right
      (Nat.le_of_lt (hstrict 0 (by omega)))
    have hprefix :
        motifPower (f 0).motif d ++ (f 0).right.drop d = (f 0).right := by
      calc
        motifPower (f 0).motif d ++ (f 0).right.drop d =
            motifPower [q 0] d ++ (f 0).right.drop d :=
          congrArg (fun B : List Nat => motifPower B d ++ (f 0).right.drop d)
            (hmq 0 (by omega))
        _ = (f 0).right := hA.symm
    change centralDefect
      (⟨(f 0).left, (f 0).motif,
        motifPower (f 0).motif d ++ (f 0).right.drop d,
        (f 0).center⟩ : Frame) = 0 at h
    rw [hprefix] at h
    exact hNonzero h
  have hstock : ∀ j, j ≤ p →
      frontStock (q j) (f j).right =
        d + frontStock (q j) (F j).right := by
    intro j hj
    have hA := stock_prefix (q j) d (f j).right
      (Nat.le_of_lt (hstrict j hj))
    have h := front_power (q j) d ((f j).right.drop d)
    rw [← hA] at h
    exact h
  have hpositive : ∀ j, j ≤ p → 1 ≤ frontStock (q j) (F j).right := by
    intro j hj
    have hs := hstock j hj
    have hgt := hstrict j hj
    omega
  refine ⟨d, F, E, hreturnF, ?_, ?_, hnonzeroF, ?_, r, hr, ?_⟩
  · intro j
    rfl
  · intro j hj
    exact (Classical.choice (hedges j hj)).property
  · intro j hj
    refine ⟨hstock j hj, hpositive j hj, ?_, ?_⟩
    · have hA := stock_prefix (q j) d (f j).right
        (Nat.le_of_lt (hstrict j hj))
      have hl := congrArg List.length hA
      simp only [List.length_append, power_length] at hl
      change (f j).right.length = 1*d + ((f j).right.drop d).length at hl
      change (f j).right.length = d + ((f j).right.drop d).length
      omega
    · intro k
      have hA := stock_prefix (q j) d (f j).right
        (Nat.le_of_lt (hstrict j hj))
      have hR : (f j).right = motifPower (f j).motif d ++ (F j).right := by
        simpa only [hmq j hj] using hA
      exact right_shift_word (f j) d (F j).right hR k
  · have hqr' : q r = qr := by
      change (f r).motif.getD 0 0 = qr
      rw [hmr] <;> rfl
    have hKmin : frontStock (q r) (f r).right = m := by
      simpa only [hqr'] using hKr
    have hs := hstock r (by omega)
    change frontStock (q r) (F r).right = 1
    omega

#print axioms P196.OriginalMotifScalarMinimumStockNormalization.returned_scalar_minimum_stock_one

end P196.OriginalMotifScalarMinimumStockNormalization
