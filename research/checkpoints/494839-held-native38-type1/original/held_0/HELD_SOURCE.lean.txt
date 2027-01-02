import P196.OriginalMotifScalarRightStockPositive
import P196.OriginalMotifSquare
import P196.OriginalMotifZeroRightEdge
import P196.OriginalMotifRightPadding

/-!
A complete nonzero-defect scalar-six/twelve return has a growth phase at
the minimum positive right-stock depth whose actual suffix cut does not
reset to the loop high carry. The witness retains both complete PairPaths,
the original finite caps, true center, and the exact original edge.

If every minimum-depth cut reset, the accepted end-high trace agreement
would allow the same number of stock cells to be removed at every phase.
The resulting complete returned path would have zero right stock at a
minimum phase, contradicting the existing all-phase stock positivity.
No local inverse-padding rule is assumed, and no returned-cycle existence,
cycle exclusion, actual196 entry, or sign-preservation claim is made.

The private trace and loop-power group is copied literally from the
qualified ZeroRightEdge sourcec15a. The scalar carry/target group is
literal StockPositive7b09 reuse, and the suffix-state/front-stock group
is literal BirthSign6e1 reuse. Public pairPath_split, right-padding defect
scaling and returned_scalar_right_stock_pos are used directly.
SOURCE_ONLY_UNCOMPILED. No compiler, native, grid, or ref action.
-/
namespace P196.OriginalMotifScalarMinimumStockReset

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarRightStockPositive
open P196.OriginalMotifRightPadding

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

private def scalarAlias (q : Nat) : Nat :=
  if q = 6 then 15 else 3

private def SuffixState (h q : Nat) (s : State) : Prop :=
  s.overflow = h ∧
  s.low = (if q = 6 then 0 else 1) ∧
  s.high ≤ 1 ∧
  (h = 0 → s.high = (if q = 6 then 0 else 1) ∧ s.delay = -1) ∧
  (h = 1 → s.delay = Int.ofNat ((q + s.high) % 10))

private theorem scalar_port_suffix_state
    (h q : Nat) (hq : q = 6 ∨ q = 12) (hh : h ≤ 1) :
    SuffixState h q (scalarPort h q) := by
  have hc : h = 0 ∨ h = 1 := by omega
  rcases hc with rfl | rfl <;>
    rcases hq with rfl | rfl <;>
    simp [SuffixState, scalarPort]

private theorem edge_suffix_state {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    SuffixState e.overflow q e.port := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget e.prefixPath (by exact Nat.zero_le 1)
  have ho := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at ho
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  have hs := (scalar_loop_state hp hq hl ho).1
  rw [hs]
  exact scalar_port_suffix_state e.overflow q hq e.start_valid

private theorem stock_emission_input
    {h q r : Nat} {s t : State}
    (hq : q = 6 ∨ q = 12) (hh : h ≤ 1)
    (he : Transition s r t) (hs : SuffixState h q s)
    (hAvoid : h = 1 → r ≠ scalarAlias q)
    (hem : emit s r t.high = 18 - q) :
    r = q ∧ (h = 0 → t.high = (if q = 6 then 0 else 1)) := by
  have hr := he.1
  have ht := he.2.2.1
  have hcarry := he.2.2.2.1
  have hl := hs.2.1
  have hb := hs.2.2.1
  have hc : h = 0 ∨ h = 1 := by omega
  rcases hc with h0 | h1
  · have hf := hs.2.2.2.1 h0
    have hem' : (r + s.low) % 10 + (r + t.high) % 10 = 18 - q := by
      simpa only [emit, hs.1, h0, if_pos rfl, ite_true] using hem
    rcases hq with rfl | rfl
    · simp only [if_pos rfl, ite_true] at hl hf
      have heq : r = 6 := by omega
      have hhi : t.high = 0 := by omega
      exact ⟨heq, fun _ => by simpa only [if_pos rfl, ite_true] using hhi⟩
    · have hne : ¬ (12 : Nat) = 6 := by decide
      simp only [if_neg hne] at hl hf
      have heq : r = 12 := by omega
      have hhi : t.high = 1 := by omega
      exact ⟨heq, fun _ => by simpa only [if_neg hne] using hhi⟩
  · have hd := congrArg Int.toNat (hs.2.2.2.2 h1)
    change s.delay.toNat = (q + s.high) % 10 at hd
    have hem' : (r + s.low) % 10 + s.delay.toNat = 18 - q := by
      simpa only [emit, hs.1, h1, if_neg (by decide : ¬ (1 : Nat) = 0)]
        using hem
    have ha := hAvoid h1
    rcases hq with rfl | rfl
    · simp only [scalarAlias, if_pos rfl, ite_true] at hl ha
      have heq : r = 6 := by
        by_cases hz : s.high = 0
        · omega
        · have hone : s.high = 1 := by omega
          omega
      refine ⟨heq, ?_⟩
      intro hz
      omega
    · have hne : ¬ (12 : Nat) = 6 := by decide
      simp only [scalarAlias, if_neg hne] at hl ha
      have heq : r = 12 := by
        by_cases hz : s.high = 0
        · omega
        · have hone : s.high = 1 := by omega
          omega
      refine ⟨heq, ?_⟩
      intro hz
      omega

private theorem stock_emission_step
    {h q r : Nat} {s t : State}
    (hq : q = 6 ∨ q = 12) (hh : h ≤ 1)
    (he : Transition s r t) (hs : SuffixState h q s)
    (hAvoid : h = 1 → r ≠ scalarAlias q)
    (hem : emit s r t.high = 18 - q) :
    r = q ∧ SuffixState h q t := by
  obtain ⟨hr, hflat⟩ := stock_emission_input hq hh he hs hAvoid hem
  have ho := congrArg State.overflow he.2.2.2.2
  change t.overflow = s.overflow at ho
  have hl := congrArg State.low he.2.2.2.2
  change t.low = (r + s.low) / 10 at hl
  have hd := congrArg State.delay he.2.2.2.2
  change t.delay =
    (if s.overflow = 0 then -1 else Int.ofNat ((r + t.high) % 10)) at hd
  have hlow : t.low = (if q = 6 then 0 else 1) := by
    rw [hl, hr, hs.2.1]
    rcases hq with rfl | rfl <;> decide
  rw [hs.1, hr] at hd
  refine ⟨hr, ho.trans hs.1, hlow, he.2.2.1, ?_, ?_⟩
  · intro hz
    refine ⟨hflat hz, ?_⟩
    simpa only [hz, if_pos rfl, ite_true] using hd
  · intro hone
    simpa only [hone, if_neg (by decide : ¬ (1 : Nat) = 0)] using hd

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


private theorem path_first
    {s t : State} {q : Nat} {R X : List Nat}
    (hp : PairPath s (q :: R) X t) :
    ∃ u : State, ∃ Y : List Nat,
      Transition s q u ∧ X = emit s q u.high :: Y ∧
        PairPath u R Y t := by
  cases hp with
  | cons he ht => exact ⟨_, _, he, rfl, ht⟩

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem stock_prefix_state
    {h q : Nat} {s t : State}
    (hq : q = 6 ∨ q = 12) (hh : h ≤ 1)
    (hs : SuffixState h q s) (m : Nat)
    (hp : PairPath s (motifPower [q] m) (motifPower [18-q] m) t) :
    SuffixState h q t := by
  induction m generalizing s with
  | zero =>
    change PairPath s [] [] t at hp
    cases hp
    exact hs
  | succ m ih =>
    change PairPath s (q :: motifPower [q] m)
      ((18-q) :: motifPower [18-q] m) t at hp
    obtain ⟨u, Y, he, hY, ht⟩ := path_first hp
    have hem : emit s q u.high = 18-q := by
      have hc := congrArg (fun xs : List Nat => xs.getD 0 0) hY
      change 18-q = emit s q u.high at hc
      exact hc.symm
    have htail : Y = motifPower [18-q] m := by
      have hc := congrArg List.tail hY
      change motifPower [18-q] m = Y at hc
      exact hc.symm
    have hAvoid : h = 1 → q ≠ scalarAlias q := by
      intro _
      rcases hq with rfl | rfl <;> decide
    have hu := (stock_emission_step hq hh he hs hAvoid hem).2
    have ht' : PairPath u (motifPower [q] m)
        (motifPower [18-q] m) t := by
      simpa only [htail] using ht
    exact ih hu ht'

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

private theorem reset_cut_edge {a b : Frame} (e : MotifEdge a b)
    (q m : Nat) (ha : a.motif = [q]) (hb : b.motif = [18-q])
    (hbridge : e.bridge = [])
    (u : State) (Y : List Nat)
    (hpre : PairPath e.port (motifPower [q] m)
      (motifPower [18-q] m) u)
    (htail : PairPath u (a.right.drop m) Y e.finish)
    (hshort : Y ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] e.rightAdded ++ b.right.drop m)
    (hreset : u.high = e.port.high) :
    Nonempty (MotifEdge (rightDrop a m) (rightDrop b m)) := by
  have hlo : PairPath e.port (motifPower [q] m)
      (motifPower e.outMotif m) e.port := by
    simpa only [ha] using loop_power e.loop m
  have hstate : u = e.port := (pairPath_same_end_high hpre hlo hreset).1
  have hsuf : PairPath e.port (a.right.drop m) Y e.finish := by
    simpa only [hstate] using htail
  refine ⟨{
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
    right_layout := ?_
    center_layout := e.center_layout }⟩
  simpa only [rightDrop, hbridge, List.nil_append, hb] using hshort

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

private theorem finite_minimum (K : Nat → Nat) (p : Nat) :
    ∃ r, r ≤ p ∧ ∀ i, i ≤ p → K r ≤ K i := by
  induction p with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_⟩
    intro i hi
    have hz : i = 0 := by omega
    simpa only [hz] using (Nat.le_refl (K 0))
  | succ p ih =>
    obtain ⟨r, hr, hmin⟩ := ih
    by_cases hnext : K r ≤ K (p+1)
    · refine ⟨r, by omega, ?_⟩
      intro i hi
      by_cases hip : i ≤ p
      · exact hmin i hip
      · have he : i = p+1 := by omega
        simpa only [he] using hnext
    · refine ⟨p+1, Nat.le_refl _, ?_⟩
      intro i hi
      by_cases hip : i ≤ p
      · have h := hmin i hip
        omega
      · have he : i = p+1 := by omega
        simpa only [he] using (Nat.le_refl (K (p+1)))

/-- Every positive complete nonzero scalar return has a growth edge at
the minimum positive right-stock depth whose actual matched suffix cut
has a different high carry from the loop port. Both original PairPaths
and the exact full output decomposition are retained. -/
theorem returned_scalar_minimum_stock_nonreset
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∃ m : Nat, 0 < m ∧
      (∀ i, i ≤ p →
        m ≤ frontStock ((f i).motif.getD 0 0) (f i).right) ∧
      ∃ j : Nat, ∃ hj : j < p, ∃ q : Nat, ∃ u : State, ∃ Y : List Nat,
        (q = 6 ∨ q = 12) ∧ (f j).motif = [q] ∧
        frontStock q (f j).right = m ∧ (e j hj).overflow = 1 ∧
        (f j).right = motifPower [q] m ++ (f j).right.drop m ∧
        (e j hj).outRight = motifPower [18-q] m ++ Y ∧
        PairPath (e j hj).port (motifPower [q] m)
          (motifPower [18-q] m) u ∧
        PairPath u ((f j).right.drop m) Y (e j hj).finish ∧
        u.high ≠ (e j hj).port.high := by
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
  have hpositive := returned_scalar_right_stock_pos
    p hp f e hreturn hinitial hNonzero
  obtain ⟨r, hr, hminimum⟩ := finite_minimum K p
  let m : Nat := K r
  have hmpos : 0 < m := hpositive r hr
  have hmin : ∀ i, i ≤ p → m ≤ K i := hminimum
  apply Classical.byContradiction
  intro hnone
  have hedges : ∀ j, ∀ hj : j < p,
      Nonempty (MotifEdge (rightDrop (f j) m) (rightDrop (f (j+1)) m)) := by
    intro j hj
    have hqj := hq j (by omega)
    have hmotif := hmq j (by omega)
    have htarget := edge_scalar_target (e j hj) (q j) hqj hmotif
    have hrigid := returning_cycle_rigid_left p f e hreturn j hj
    have hma : m ≤ frontStock (q j) (f j).right := hmin j (by omega)
    have hmb : m ≤ frontStock (18-q j) (f (j+1)).right := by
      have h := hmin (j+1) (by omega)
      change m ≤ frontStock (q (j+1)) (f (j+1)).right at h
      simpa only [hnext j hj] using h
    obtain ⟨u, Y, hA, hOut, hPre, hTail, hShort⟩ :=
      scalar_stock_cut (e j hj) (q j) m hmotif htarget hrigid.2.1 hma hmb
    have hState := edge_suffix_state (e j hj) (q j) hqj hmotif
    have hStateU := stock_prefix_state hqj (e j hj).start_valid hState m hPre
    have hreset : u.high = (e j hj).port.high := by
      apply Classical.byContradiction
      intro hne
      have hstock :
          frontStock (q j) (f j).right =
            m + frontStock (q j) ((f j).right.drop m) := by
        calc
          frontStock (q j) (f j).right =
              frontStock (q j) (motifPower [q j] m ++ (f j).right.drop m) :=
            congrArg (frontStock (q j)) hA
          _ = m + frontStock (q j) ((f j).right.drop m) :=
            front_power (q j) m ((f j).right.drop m)
      have hnotmore : ¬ m < frontStock (q j) (f j).right := by
        intro hmore
        have htailpos : 0 < frontStock (q j) ((f j).right.drop m) := by omega
        obtain ⟨R, hR⟩ := positive_stock_head (q j) ((f j).right.drop m) htailpos
        have hpath : PairPath u (q j :: R) Y (e j hj).finish := by
          simpa only [hR] using hTail
        obtain ⟨v, he⟩ := head_transition hpath
        have hhigh := he.2.2.2.1
        have hv := he.2.2.1
        have hu : u.high = q j / 10 := by
          rcases hqj with h6 | h12
          · rw [h6] at hhigh ⊢
            omega
          · rw [h12] at hhigh ⊢
            omega
        have hport := (edge_scalar_carries (e j hj) (q j) hqj hmotif).2
        exact hne (hu.trans hport.symm)
      have hK : frontStock (q j) (f j).right = m := by omega
      have hnotflat : (e j hj).overflow ≠ 0 := by
        intro hz
        have hu := (hStateU.2.2.2.1 hz).1
        have hv := (hState.2.2.2.1 hz).1
        exact hne (hu.trans hv.symm)
      have hone : (e j hj).overflow = 1 := by
        have hbound := (e j hj).start_valid
        omega
      apply hnone
      exact ⟨m, hmpos, hmin, j, hj, q j, u, Y,
        hqj, hmotif, hK, hone, hA, hOut, hPre, hTail, hne⟩
    exact reset_cut_edge (e j hj) (q j) m hmotif htarget
      hrigid.2.1 u Y hPre hTail hShort hreset
  let F : Nat → Frame := fun j => rightDrop (f j) m
  let E : ∀ j, j < p → MotifEdge (F j) (F (j+1)) :=
    fun j hj => Classical.choice (hedges j hj)
  have hreturnF : F p = F 0 :=
    congrArg (fun a : Frame => rightDrop a m) hreturn
  have hinitialF : (F 0).motif = [6] ∨ (F 0).motif = [12] := hinitial
  have hnonzeroF : centralDefect (F 0) ≠ 0 := by
    intro hz
    have h := prepend_zero_defect (F 0) m hz
    have hA := stock_prefix (q 0) m (f 0).right (hmin 0 (by omega))
    have hprefix :
        motifPower (f 0).motif m ++ (f 0).right.drop m = (f 0).right := by
      calc
        motifPower (f 0).motif m ++ (f 0).right.drop m =
            motifPower [q 0] m ++ (f 0).right.drop m :=
          congrArg (fun B : List Nat => motifPower B m ++ (f 0).right.drop m)
            (hmq 0 (by omega))
        _ = (f 0).right := hA.symm
    change centralDefect
      (⟨(f 0).left, (f 0).motif,
        motifPower (f 0).motif m ++ (f 0).right.drop m,
        (f 0).center⟩ : Frame) = 0 at h
    rw [hprefix] at h
    exact hNonzero h
  have hpositiveF := returned_scalar_right_stock_pos
    p hp F E hreturnF hinitialF hnonzeroF r hr
  change 0 < frontStock (q r) ((f r).right.drop m) at hpositiveF
  have hA := stock_prefix (q r) m (f r).right (hmin r hr)
  have hfront := front_power (q r) m ((f r).right.drop m)
  rw [← hA] at hfront
  have hKr : frontStock (q r) (f r).right = m := rfl
  omega

#print axioms P196.OriginalMotifScalarMinimumStockReset.returned_scalar_minimum_stock_nonreset

end P196.OriginalMotifScalarMinimumStockReset
