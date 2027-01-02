import P196.OriginalMotifNineRightCore
import P196.OriginalMotifNineCoreBirth
import P196.OriginalMotifNineReturnSigns

/-!
A productive canonical nine gain strictly contracts the absolute
central defect after decimal right-cap normalization. The first emitted
nine and the complete residual terminal quotient are retained; source
alias membership alone is not the premise.

A positive complete returned path consequently has a strictly amplifying
phase with zero normalized gain. This is a full-return restriction, not
a singleton-nine exclusion, a uniform cap bound, or an actual196 claim.
The original gain may differ from its normalized gain.

The private list/value/carry adapters below are literal credited copies
from the qualified Numeric, GeometricValue, and NineReturnSigns sources.
The new estimates and returned-ratio composition start after those copies.
SOURCE_ONLY_UNCOMPILED. No native, compiler, or grid execution.
-/
namespace P196.OriginalMotifNineProductiveContraction

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifCertificate
open P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifWidthBudget
open P196.OriginalMotifPortBalance (transition_mass_balance)
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifNineRightDefect
open P196.OriginalMotifNineReturnSigns
open P196.OriginalMotifNineRightCore
open P196.OriginalMotifNineCoreBirth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private def listValue : List Nat → Nat
  | [] => 0
  | q :: xs => q + 10 * listValue xs

private theorem value_list (xs : List Nat) :
    value (fun i => xs.getD i 0) xs.length = listValue xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [List.length_cons, value_shift]
    change q + 10 * value (fun i => xs.getD i 0) xs.length =
      q + 10 * listValue xs
    rw [ih]

private theorem V_eq_listValue (w : Word) :
    V w = listValue (fullCoefficients w) :=
  value_list (fullCoefficients w)

private def endCarry : Nat → List Nat → Nat
  | c, [] => c
  | c, q :: xs => endCarry ((q + c) / 10) xs

private theorem end_append (c : Nat) (xs ys : List Nat) :
    endCarry c (xs ++ ys) = endCarry (endCarry c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons q xs ih =>
      simpa only [List.cons_append, endCarry] using ih ((q + c) / 10)

private theorem path_end {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) :
    endCarry s.low xs = t.low := by
  induction h with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
      have hl : t.low = (q + s.low) / 10 := by
        rw [he.2.2.2.2]
        rfl
      change endCarry ((q + s.low) / 10) xs = u.low
      rw [← hl]
      exact ih

private theorem path_terminal_high
    {s t : State} {R X : List Nat} (hp : PairPath s R X t) :
    ∀ c : Option Nat, Terminal t c →
      endCarry s.low (fullCoefficients (⟨R, c⟩ : Word)) = s.high := by
  induction hp with
  | nil s =>
      intro c hc
      cases c with
      | none => exact hc.2
      | some v => exact hc.2.2.2
  | @cons s t u q xs ys he ht ih =>
      intro c hc
      have hl : t.low = (q + s.low) / 10 := by
        rw [he.2.2.2.2]
        rfl
      have htail := ih c hc
      calc
        endCarry s.low (fullCoefficients (⟨q :: xs, c⟩ : Word)) =
            endCarry ((q + s.low) / 10)
              (fullCoefficients (⟨xs, c⟩ : Word) ++ [q]) := by
          simp only [fullCoefficients, List.cons_append, List.reverse_cons,
            List.append_assoc, endCarry]
        _ = endCarry t.low
              (fullCoefficients (⟨xs, c⟩ : Word) ++ [q]) := by rw [hl]
        _ = endCarry
              (endCarry t.low (fullCoefficients (⟨xs, c⟩ : Word))) [q] :=
          end_append t.low (fullCoefficients (⟨xs, c⟩ : Word)) [q]
        _ = endCarry t.high [q] := by rw [htail]
        _ = s.high := he.2.2.2.1

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

private theorem singleton_loop_data {s : State} {q : Nat}
    {ys : List Nat} (hp : PairPath s [q] ys s) :
    Transition s q s ∧ ys = [emit s q s.high] := by
  cases hp with
  | cons hst htail =>
    cases htail
    exact ⟨hst, rfl⟩

private theorem singleton_nine_loop_carries {s : State}
    (hp : PairPath s [9] [9] s) :
    s.low + s.high = 1 := by
  obtain ⟨hstep, houtput⟩ := singleton_loop_data hp
  have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) houtput
  change (9 : Nat) = emit s 9 s.high at hhead
  have hmass := transition_mass_balance hstep
  rw [← hhead] at hmass
  omega

private theorem endCarry_value (c : Nat) (xs : List Nat) :
    endCarry c xs = (listValue xs + c) / 10 ^ xs.length := by
  induction xs generalizing c with
  | nil =>
    simp only [endCarry, listValue, List.length_nil, Nat.pow_zero,
      Nat.zero_add, Nat.div_one]
  | cons q xs ih =>
    rw [endCarry, ih, listValue, List.length_cons]
    have hd := Nat.add_mul_div_left (q + c) (listValue xs)
      (by decide : 0 < (10 : Nat))
    calc
      (listValue xs + (q + c) / 10) / 10 ^ xs.length =
          ((q + c) / 10 + listValue xs) / 10 ^ xs.length := by
        rw [Nat.add_comm (listValue xs)]
      _ = ((q + c + 10 * listValue xs) / 10) / 10 ^ xs.length := by
        rw [hd]
      _ = (q + c + 10 * listValue xs) / (10 * 10 ^ xs.length) :=
        Nat.div_div_eq_div_mul _ _ _
      _ = (q + 10 * listValue xs + c) / 10 ^ (xs.length + 1) := by
        rw [Nat.pow_succ]
        congr 1 <;> omega

private theorem nine_defect_formula (a : Frame) (hInput : a.motif = [9]) :
    centralDefect a =
      9 * (1 + (V (⟨a.right, a.center⟩ : Word) : Int) -
        ((10 ^ width (⟨a.right, a.center⟩ : Word) : Nat) : Int)) := by
  unfold centralDefect
  rw [hInput]
  change (9 : Int) + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      (10 : Int) ^ width (⟨a.right, a.center⟩ : Word) * 9 =
    9 * (1 + (V (⟨a.right, a.center⟩ : Word) : Int) -
      ((10 ^ width (⟨a.right, a.center⟩ : Word) : Nat) : Int))
  rw [Int.natCast_pow]
  change (9 : Int) + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      (10 : Int) ^ width (⟨a.right, a.center⟩ : Word) * 9 =
    9 * (1 + (V (⟨a.right, a.center⟩ : Word) : Int) -
      (10 : Int) ^ width (⟨a.right, a.center⟩ : Word))
  simp only [Int.mul_sub, Int.mul_add, Int.mul_one]
  omega

private theorem listValue_append (xs ys : List Nat) :
    listValue (xs ++ ys) =
      listValue xs + 10 ^ xs.length * listValue ys := by
  induction xs with
  | nil => simp [listValue]
  | cons q xs ih =>
    simp only [List.cons_append, listValue, List.length_cons, ih,
      Nat.pow_succ, Nat.mul_add]
    simp only [Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem listValue_outer (q : Nat) (xs : List Nat) :
    listValue (q :: (xs ++ [q])) =
      q + 10 * listValue xs + q * 10 ^ (xs.length + 1) := by
  rw [listValue, listValue_append]
  simp only [listValue, Nat.mul_zero, Nat.add_zero, Nat.pow_succ, Nat.mul_add]
  simp only [Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp only [motifPower, List.length_nil, Nat.mul_zero]
  | succ n ih =>
      simp only [motifPower, List.length_append, ih, Nat.mul_succ]
      exact Nat.add_comm _ _

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem inner_width (R : List Nat) (c : Option Nat) :
    width (⟨R, c⟩ : Word) = 2 * R.length + c.toList.length := by
  simp only [width, fullCoefficients, List.length_append, List.length_reverse]
  omega

private theorem outer_width (q : Nat) (R : List Nat) (c : Option Nat) :
    width (⟨q :: R, c⟩ : Word) = width (⟨R, c⟩ : Word) + 2 := by
  rw [inner_width, inner_width, List.length_cons]
  omega

private theorem outer_value (q : Nat) (R : List Nat) (c : Option Nat) :
    V (⟨q :: R, c⟩ : Word) =
      q + 10 * V (⟨R, c⟩ : Word) +
        q * 10 ^ (width (⟨R, c⟩ : Word) + 1) := by
  have h := listValue_outer q (fullCoefficients (⟨R, c⟩ : Word))
  simpa only [V_eq_listValue, width, fullCoefficients, List.cons_append,
    List.reverse_cons, List.append_assoc] using h

private theorem suffix_quotient
    {s t : State} {R X : List Nat} {c : Option Nat}
    (hp : PairPath s R X t) (hc : Terminal t c) :
    (V (⟨R, c⟩ : Word) + s.low) / 10 ^ width (⟨R, c⟩ : Word) =
      s.high := by
  have h := path_terminal_high hp c hc
  rw [endCarry_value, ← V_eq_listValue] at h
  exact h

private theorem path_first
    {s t : State} {q : Nat} {R X : List Nat}
    (hp : PairPath s (q :: R) X t) :
    ∃ u : State, ∃ Y : List Nat,
      Transition s q u ∧ X = emit s q u.high :: Y ∧
        PairPath u R Y t := by
  cases hp with
  | cons he ht => exact ⟨_, _, he, rfl, ht⟩

private theorem value_bound (xs : List Nat)
    (hb : ∀ q, q ∈ xs → q ≤ 18) :
    listValue xs + 2 ≤ 2 * 10 ^ xs.length := by
  revert hb
  induction xs with
  | nil => intro _; decide
  | cons q xs ih =>
    intro hb
    have hq : q ≤ 18 := hb q (by simp)
    have hxs : ∀ r, r ∈ xs → r ≤ 18 := by
      intro r hr
      exact hb r (by simp only [List.mem_cons]; exact Or.inr hr)
    have hh := ih hxs
    simp only [listValue, List.length_cons, Nat.pow_succ]
    omega

private theorem flat_path_output_bound
    {s t : State} {xs ys : List Nat} (hp : PairPath s xs ys t) :
    s.overflow = 0 → ∀ q, q ∈ ys → q ≤ 18 := by
  induction hp with
  | nil s =>
    intro _ q hq
    cases hq
  | @cons s t u q xs ys he ht ih =>
    intro hf r hr
    have htflat := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at htflat
    rcases List.mem_cons.mp hr with rfl | hr
    · have hl : (q + s.low) % 10 < 10 := Nat.mod_lt _ (by decide)
      have hh : (q + t.high) % 10 < 10 := Nat.mod_lt _ (by decide)
      simp only [emit, if_pos hf]
      omega
    · exact ih (htflat.trans hf) r hr

private theorem flat_edge_layout {a b : Frame} (e : MotifEdge a b)
    (hf : e.overflow = 0) (hbridge : e.bridge = []) :
    e.outRight = motifPower b.motif e.rightAdded ++ b.right ∧
      b.center = a.center.map (fun v => 2 * ((v + e.finish.low) % 10)) := by
  have hp := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at hp
  have hz : e.finish.overflow = 0 :=
    (path_overflow e.suffix).trans (hp.trans hf)
  have hx : terminalExtra e.finish a.center = none := by
    unfold terminalExtra
    rw [hz] <;> rfl
  constructor
  · simpa only [hbridge, hx, Option.toList_none, List.nil_append,
      List.append_nil] using e.right_layout
  · simpa only [terminalCenter, hz, if_pos rfl] using e.center_layout.symm

private theorem flat_target_value_bound {a b : Frame} (e : MotifEdge a b)
    (hf : e.overflow = 0) (hbridge : e.bridge = []) :
    V (⟨b.right, b.center⟩ : Word) + 2 ≤
      2 * 10 ^ width (⟨b.right, b.center⟩ : Word) := by
  have hp := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at hp
  have hpath := flat_path_output_bound e.suffix (hp.trans hf)
  have hlayout := flat_edge_layout e hf hbridge
  have hr : ∀ q, q ∈ b.right → q ≤ 18 := by
    intro q hq
    apply hpath q
    rw [hlayout.1]
    exact List.mem_append.mpr (Or.inr hq)
  have hc : ∀ q, q ∈ b.center.toList → q ≤ 18 := by
    intro q hq
    rw [hlayout.2] at hq
    cases hcenter : a.center with
    | none =>
      simp only [hcenter, Option.map_none, Option.toList_none] at hq
      cases hq
    | some v =>
      rw [hcenter] at hq
      change q ∈ [2 * ((v + e.finish.low) % 10)] at hq
      have hqeq : q = 2 * ((v + e.finish.low) % 10) :=
        List.mem_singleton.mp hq
      have hmod : (v + e.finish.low) % 10 < 10 :=
        Nat.mod_lt _ (by decide)
      omega
  have hb : ∀ q, q ∈ fullCoefficients (⟨b.right, b.center⟩ : Word) →
      q ≤ 18 := by
    intro q hq
    change q ∈ (b.right ++ b.center.toList) ++ b.right.reverse at hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact hr q hq
      · exact hc q hq
    · exact hr q (by simpa only [List.mem_reverse] using hq)
  simpa only [V_eq_listValue, width] using
    value_bound (fullCoefficients (⟨b.right, b.center⟩ : Word)) hb

private theorem flat_target_defect_bound {a b : Frame} (e : MotifEdge a b)
    (hf : e.overflow = 0) (hbridge : e.bridge = [])
    (hb : b.motif = [9]) :
    (centralDefect b).natAbs ≤ 9 * 10 ^ width (⟨b.right, b.center⟩ : Word) := by
  have hv := flat_target_value_bound e hf hbridge
  have hvi := Int.ofNat_le.mpr hv
  simp only [Int.ofNat_add, Int.ofNat_mul] at hvi
  have hfml := nine_defect_formula b hb
  have hn : (0 : Int) ≤ (V (⟨b.right, b.center⟩ : Word) : Int) :=
    Int.ofNat_zero_le _
  have hd : (0 : Int) < ((10 ^ width (⟨b.right, b.center⟩ : Word) : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  have ha : ((centralDefect b).natAbs : Int) ≤
      9 * ((10 ^ width (⟨b.right, b.center⟩ : Word) : Nat) : Int) := by
    rcases Int.natAbs_eq (centralDefect b) with he | he <;> omega
  apply Int.ofNat_le.mp
  rw [Int.ofNat_mul]
  exact ha


private theorem productive_magnitude_lower {a b : Frame}
    (e : MotifEdge a b) (hInput : a.motif = [9])
    (hOutput : e.outMotif = [9]) (hbridge : e.bridge = [])
    (hcore : a.right.head? ≠ some 9) (hgain : 0 < e.rightAdded) :
    9 * 10 ^ width (⟨a.right, a.center⟩ : Word) + 90 ≤
      2 * (centralDefect a).natAbs := by
  have hlocal := nine_core_right_birth e hInput hOutput hbridge hcore hgain
  have hf : e.overflow = 0 := hlocal.1
  have hp := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at hp
  have hfport : e.port.overflow = 0 := hp.trans hf
  have hb : b.motif = [9] := by
    simpa only [hbridge, hOutput, List.append_nil, List.nil_append] using
      e.bridge_layout
  have hlayout := (flat_edge_layout e hf hbridge).1
  obtain ⟨g, hg⟩ := Nat.exists_eq_succ_of_ne_zero
    (by omega : e.rightAdded ≠ 0)
  have houthead : e.outRight.head? = some 9 := by
    rw [hb, hg] at hlayout
    have hh := congrArg List.head? hlayout
    change e.outRight.head? = some 9 at hh
    exact hh
  have hnonempty : a.right ≠ [] := by
    intro hnil
    rcases hlocal.2 with ⟨_, hh⟩ | ⟨_, hh⟩ <;>
      rw [hnil] at hh <;> cases hh
  obtain ⟨q, R, hright⟩ : ∃ q : Nat, ∃ R : List Nat, a.right = q :: R := by
    cases hr : a.right with
    | nil => exact False.elim (hnonempty hr)
    | cons q R => exact ⟨q, R, rfl⟩
  have hpath : PairPath e.port (q :: R) e.outRight e.finish := by
    simpa only [hright] using e.suffix
  obtain ⟨u, Y, he, hY, htail⟩ := path_first hpath
  have hem : emit e.port q u.high = 9 := by
    have hh := congrArg List.head? hY
    rw [houthead] at hh
    change some 9 = some (emit e.port q u.high) at hh
    exact (Option.some.inj hh).symm
  have hemflat :
      (q + e.port.low) % 10 + (q + u.high) % 10 = 9 := by
    simpa only [emit, if_pos hfport] using hem
  have hulow := congrArg State.low he.2.2.2.2
  change u.low = (q + e.port.low) / 10 at hulow
  have huhigh : u.high ≤ 1 := he.2.2.1
  have hquot := suffix_quotient htail e.terminal
  let W : Nat := width (⟨R, a.center⟩ : Word)
  let D : Nat := 10 ^ W
  have hDpos : 0 < D := Nat.pow_pos (by decide)
  have hp1 : 10 ^ (W + 1) = 10 * D := by
    dsimp only [D]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hp2 : 10 ^ (W + 2) = 100 * D := by
    dsimp only [D]
    simp only [Nat.pow_succ]
    omega
  have hw : width (⟨a.right, a.center⟩ : Word) = W + 2 := by
    rw [hright, outer_width]
  have hpow : 10 ^ width (⟨a.right, a.center⟩ : Word) = 100 * D := by
    rw [hw, hp2]
  have hv :
      V (⟨a.right, a.center⟩ : Word) =
        q + 10 * V (⟨R, a.center⟩ : Word) + q * (10 * D) := by
    rw [hright, outer_value]
    change q + 10 * V (⟨R, a.center⟩ : Word) + q * 10 ^ (W + 1) =
      q + 10 * V (⟨R, a.center⟩ : Word) + q * (10 * D)
    rw [hp1]
  have hformula := nine_defect_formula a hInput
  rw [hpow] at hformula
  simp only [Int.ofNat_mul] at hformula
  change (V (⟨R, a.center⟩ : Word) + u.low) / D = u.high at hquot
  rcases hlocal.2 with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · rw [hright] at hh
    change some q = some 14 at hh
    have hq : q = 14 := Option.some.inj hh
    subst q
    have hu0 : u.low = 1 := by omega
    have hu1 : u.high = 1 := by omega
    rw [hu0, hu1] at hquot
    have hdecomp :=
      Nat.mod_add_div (V (⟨R, a.center⟩ : Word) + 1) D
    rw [hquot, Nat.mul_one] at hdecomp
    have htailLower : D ≤ V (⟨R, a.center⟩ : Word) + 1 := by omega
    have hvalueLower :
        150 * D + 5 ≤ V (⟨a.right, a.center⟩ : Word) + 1 := by omega
    have hvi := Int.ofNat_le.mpr hvalueLower
    simp only [Int.ofNat_add, Int.ofNat_mul] at hvi
    have hab : centralDefect a ≤ ((centralDefect a).natAbs : Int) :=
      Int.le_natAbs
    rw [hpow]
    apply Int.ofNat_le.mp
    simp only [Int.ofNat_add, Int.ofNat_mul]
    omega
  · rw [hright] at hh
    change some q = some 4 at hh
    have hq : q = 4 := Option.some.inj hh
    subst q
    have hu0 : u.low = 0 := by omega
    have hu1 : u.high = 0 := by omega
    rw [hu0, hu1, Nat.add_zero] at hquot
    have htailUpper : V (⟨R, a.center⟩ : Word) < D :=
      Nat.lt_of_div_eq_zero hDpos hquot
    have hvalueUpper :
        V (⟨a.right, a.center⟩ : Word) + 6 ≤ 50 * D := by omega
    have hvi := Int.ofNat_le.mpr hvalueUpper
    simp only [Int.ofNat_add, Int.ofNat_mul] at hvi
    have hab : -centralDefect a ≤ ((centralDefect a).natAbs : Int) := by
      have hh : -centralDefect a ≤ ((-centralDefect a).natAbs : Int) :=
        Int.le_natAbs
      simpa only [Int.natAbs_neg] using hh
    rw [hpow]
    apply Int.ofNat_le.mp
    simp only [Int.ofNat_add, Int.ofNat_mul]
    omega

private theorem flat_right_widths {a b : Frame} (e : MotifEdge a b)
    (hf : e.overflow = 0) (hbridge : e.bridge = []) (hb : b.motif = [9]) :
    a.right.length = b.right.length + e.rightAdded ∧
      width (⟨a.right, a.center⟩ : Word) =
        width (⟨b.right, b.center⟩ : Word) + 2 * e.rightAdded := by
  have hlayout := flat_edge_layout e hf hbridge
  have hpathLength : a.right.length = e.outRight.length :=
    (path_length e.suffix).symm
  have hright := congrArg List.length hlayout.1
  rw [List.length_append, power_length, hb] at hright
  change e.outRight.length = 1 * e.rightAdded + b.right.length at hright
  have hr : a.right.length = b.right.length + e.rightAdded := by omega
  have hc : b.center.toList.length = a.center.toList.length := by
    rw [hlayout.2]
    cases a.center <;> rfl
  refine ⟨hr, ?_⟩
  rw [inner_width, inner_width, hr, hc]
  omega

private theorem productive_scale_estimate (A B D E T : Nat)
    (hT : 10 ≤ T) (hD : D = E * T * T)
    (hlower : 9 * D + 90 ≤ 2 * A) (hupper : B ≤ 9 * E) :
    5 * B * T < A := by
  have hu := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right T hupper)
  have ht := Nat.mul_le_mul_left (9 * E * T) hT
  have ht' : 10 * (9 * E * T) ≤ 9 * D := by
    rw [hD]
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using ht
  have hbound : 10 * (B * T) ≤ 9 * D := Nat.le_trans hu ht'
  have hfinal : 5 * (B * T) < A := by omega
  simpa only [Nat.mul_assoc] using hfinal

/-- A positive gain from the canonical right cap strictly contracts
the absolute normalized central defect by more than a factor of five.
The full edge supplies the actual first emitted nine and residual center;
the estimate does not follow from source alias membership alone. -/
theorem nine_productive_core_contracts {a b : Frame}
    (e : MotifEdge a b) (hInput : a.motif = [9])
    (hOutput : e.outMotif = [9]) (hbridge : e.bridge = [])
    (hcore : a.right.head? ≠ some 9) (hgain : 0 < e.rightAdded) :
    5 * (centralDefect b).natAbs * 10 ^ a.right.length <
      (centralDefect a).natAbs * 10 ^ b.right.length := by
  have hlocal := nine_core_right_birth e hInput hOutput hbridge hcore hgain
  have hf : e.overflow = 0 := hlocal.1
  have hb : b.motif = [9] := by
    simpa only [hbridge, hOutput, List.append_nil, List.nil_append] using
      e.bridge_layout
  have hwidth := flat_right_widths e hf hbridge hb
  have hlower := productive_magnitude_lower e hInput hOutput hbridge hcore hgain
  have hupper := flat_target_defect_bound e hf hbridge hb
  let T : Nat := 10 ^ e.rightAdded
  have hT : 10 ≤ T := by
    obtain ⟨g, hg⟩ := Nat.exists_eq_succ_of_ne_zero
      (by omega : e.rightAdded ≠ 0)
    have hpos : 0 < 10 ^ g := Nat.pow_pos (by decide)
    dsimp only [T]
    rw [hg, Nat.pow_succ]
    omega
  have hpow :
      10 ^ width (⟨a.right, a.center⟩ : Word) =
        10 ^ width (⟨b.right, b.center⟩ : Word) * T * T := by
    rw [hwidth.2, Nat.pow_add 10
      (width (⟨b.right, b.center⟩ : Word)) (2 * e.rightAdded)]
    have htwice : 10 ^ (2 * e.rightAdded) = T * T := by
      rw [show 2 * e.rightAdded = e.rightAdded + e.rightAdded by omega,
        Nat.pow_add 10 e.rightAdded e.rightAdded]
    rw [htwice]
    change 10 ^ width (⟨b.right, b.center⟩ : Word) * (T * T) =
      10 ^ width (⟨b.right, b.center⟩ : Word) * T * T
    exact (Nat.mul_assoc _ _ _).symm
  have hcontract := productive_scale_estimate
    (centralDefect a).natAbs (centralDefect b).natAbs
    (10 ^ width (⟨a.right, a.center⟩ : Word))
    (10 ^ width (⟨b.right, b.center⟩ : Word)) T hT hpow hlower hupper
  have hscaled := Nat.mul_lt_mul_of_pos_right hcontract
    (Nat.pow_pos (by decide) : 0 < 10 ^ b.right.length)
  have hrightPow : 10 ^ a.right.length = 10 ^ b.right.length * T := by
    rw [hwidth.1, Nat.pow_add 10 b.right.length e.rightAdded]
  rw [hrightPow]
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hscaled


private theorem cross_le_trans (a b c d e f : Nat) (hd : 0 < d)
    (hfirst : a * d ≤ c * b) (hsecond : c * f ≤ e * d) :
    a * f ≤ e * b := by
  have hleft := Nat.mul_le_mul_right f hfirst
  have hright := Nat.mul_le_mul_right b hsecond
  have hmid : c * b * f = c * f * b := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hmid] at hleft
  have hwhole := Nat.le_trans hleft hright
  have hcancel : d * (a * f) ≤ d * (e * b) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hwhole
  exact Nat.le_of_mul_le_mul_left hcancel hd

private theorem cross_lt_le_trans (a b c d e f : Nat) (hd : 0 < d)
    (hfirst : a * d < c * b) (hsecond : c * f ≤ e * d)
    (hf : 0 < f) :
    a * f < e * b := by
  have hleft := Nat.mul_lt_mul_of_pos_right hfirst hf
  have hright := Nat.mul_le_mul_right b hsecond
  have hmid : c * b * f = c * f * b := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hmid] at hleft
  have hwhole := Nat.lt_of_lt_of_le hleft hright
  have hcancel : d * (a * f) < d * (e * b) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hwhole
  apply Classical.byContradiction
  intro hnot
  have hback : e * b ≤ a * f := by omega
  have hm := Nat.mul_le_mul_left d hback
  omega

private theorem cross_chain (p : Nat) (A B : Nat → Nat)
    (hB : ∀ j, j ≤ p → 0 < B j)
    (hstep : ∀ j, j < p → A (j + 1) * B j ≤ A j * B (j + 1)) :
    ∀ n, n ≤ p → ∀ j, j ≤ n → A n * B j ≤ A j * B n := by
  intro n
  induction n with
  | zero =>
    intro _ j hj
    have hz : j = 0 := by omega
    subst j
    exact Nat.le_refl _
  | succ n ih =>
    intro hn j hj
    by_cases hjn : j ≤ n
    · exact cross_le_trans (A (n + 1)) (B (n + 1)) (A n) (B n)
        (A j) (B j) (hB n (by omega))
        (hstep n (by omega)) (ih (by omega) j hjn)
    · have he : j = n + 1 := by omega
      subst j
      exact Nat.le_refl _

/- The finite positive-sum selection is the same local argument used in
the complete CanonicalAlias consumer; it creates no recurrence premise. -/
private theorem positive_budget_index (p : Nat) (g : Nat → Nat)
    (hpositive : 0 < budgetSum g p) :
    ∃ j, j < p ∧ 0 < g j := by
  apply Classical.byContradiction
  intro hnone
  have hz : ∀ j, j < p → g j = 0 := by
    intro j hj
    have hn : ¬ 0 < g j := by
      intro hpos
      exact hnone ⟨j, hj, hpos⟩
    omega
  have hsum : ∀ t, t ≤ p → budgetSum g t = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      rfl
    | succ t ih =>
      intro ht
      rw [budgetSum, ih (by omega), hz t (by omega)]
  have hzero := hsum p (Nat.le_refl p)
  omega

private theorem closed_chain_amplifier
    (p : Nat) (A B g : Nat → Nat)
    (hB : ∀ j, j ≤ p → 0 < B j)
    (hAreturn : A p = A 0) (hBreturn : B p = B 0)
    (hpositive : 0 < budgetSum g p)
    (hcontract : ∀ j, j < p → 0 < g j →
      5 * A (j + 1) * B j < A j * B (j + 1)) :
    ∃ j, j < p ∧ g j = 0 ∧ A j * B (j + 1) < A (j + 1) * B j := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hstep : ∀ j, j < p →
      A (j + 1) * B j ≤ A j * B (j + 1) := by
    intro j hj
    by_cases hz : g j = 0
    · have hn : ¬ A j * B (j + 1) < A (j + 1) * B j := by
        intro hlt
        exact hnone ⟨j, hj, hz, hlt⟩
      omega
    · have hstrict := hcontract j hj (by omega)
      have he : 5 * A (j + 1) * B j = 5 * (A (j + 1) * B j) :=
        Nat.mul_assoc _ _ _
      rw [he] at hstrict
      omega
  obtain ⟨j, hj, hg⟩ := positive_budget_index p g hpositive
  have hc := hcontract j hj hg
  have he : 5 * A (j + 1) * B j = 5 * (A (j + 1) * B j) :=
    Nat.mul_assoc _ _ _
  rw [he] at hc
  have hstrict : A (j + 1) * B j < A j * B (j + 1) := by omega
  have hpref := cross_chain p A B hB hstep j (by omega) 0 (by omega)
  have hsuff := cross_chain p A B hB hstep p (Nat.le_refl _)
    (j + 1) (by omega)
  have hstrict0 := cross_lt_le_trans (A (j + 1)) (B (j + 1))
    (A j) (B j) (A 0) (B 0) (hB j (by omega))
    hstrict hpref (hB 0 (by omega))
  rw [hAreturn, hBreturn] at hsuff
  omega

private theorem core_head_ne_nine (a : Frame) :
    (rightNineCore a).right.head? ≠ some 9 := by
  cases hright : (rightNineCore a).right with
  | nil =>
    intro h
    cases h
  | cons q qs =>
    intro h
    have hq : q = 9 := Option.some.inj h
    apply (right_nine_core_spec a).2.1 qs
    simpa only [hq] using hright

/-- A positive complete returned nine path has a compensating strict
increase of the absolute normalized core defect. Its normalized gain
is zero, expressed by the exact original-gain/right-count balance.
The original gain is not silently identified with the normalized gain. -/
theorem returned_nine_core_has_nonproductive_amplification
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (gOriginal : Nat → Nat)
    (hgOriginal : ∀ j (hj : j < p), gOriginal j = (e j hj).added)
    (hpositive : 0 < budgetSum gOriginal p) :
    ∃ j, ∃ hj : j < p,
      (e j hj).added + rightNineCount (f (j + 1)) = rightNineCount (f j) ∧
      (centralDefect (rightNineCore (f j))).natAbs *
          10 ^ (rightNineCore (f (j + 1))).right.length <
        (centralDefect (rightNineCore (f (j + 1)))).natAbs *
          10 ^ (rightNineCore (f j)).right.length := by
  classical
  obtain ⟨v, hreturnV, hframe, hfields, hbudget⟩ :=
    returned_nine_right_core p hp f e hreturn hInitial
  let g : Nat → Nat := fun j =>
    if hj : j < p then (v j hj).added else 0
  let A : Nat → Nat := fun j => (centralDefect (rightNineCore (f j))).natAbs
  let B : Nat → Nat := fun j => 10 ^ (rightNineCore (f j)).right.length
  have hg : ∀ j (hj : j < p), g j = (v j hj).added := by
    intro j hj
    simp only [g, dif_pos hj]
  have hsum := hbudget gOriginal g hgOriginal hg
  have hpositiveV : 0 < budgetSum g p := by omega
  have hcontract : ∀ j, j < p → 0 < g j →
      5 * A (j + 1) * B j < A j * B (j + 1) := by
    intro j hj hgain
    rw [hg j hj] at hgain
    have hr := returning_cycle_rigid_left p
      (fun j => rightNineCore (f j)) v hreturnV j hj
    have hInputV : (rightNineCore (f j)).motif = [9] :=
      (hframe j (Nat.le_of_lt hj)).2.1
    have hTargetV : (rightNineCore (f (j + 1))).motif = [9] :=
      (hframe (j + 1) (by omega)).2.1
    have hOutputV : (v j hj).outMotif = [9] :=
      hr.2.2.2.1.trans hTargetV
    have hne : (rightNineCore (f (j + 1))).motif ≠ [] := by
      rw [hTargetV]
      intro h
      cases h
    have hleft := hr.2.2.1 hne
    have hsplit := (v j hj).added_split
    rw [hleft, Nat.zero_add] at hsplit
    have hright : 0 < (v j hj).rightAdded := by omega
    exact nine_productive_core_contracts (v j hj)
      hInputV hOutputV hr.2.1 (core_head_ne_nine (f j)) hright
  have hB : ∀ j, j ≤ p → 0 < B j := by
    intro j _
    exact Nat.pow_pos (by decide)
  have hAreturn : A p = A 0 :=
    congrArg (fun a : Frame => (centralDefect a).natAbs) hreturnV
  have hBreturn : B p = B 0 :=
    congrArg (fun a : Frame => (10 : Nat) ^ a.right.length) hreturnV
  obtain ⟨j, hj, hzero, hamplify⟩ :=
    closed_chain_amplifier p A B g hB hAreturn hBreturn
      hpositiveV hcontract
  rw [hg j hj] at hzero
  rcases hfields j hj with ⟨_, _, _, _, _, _, _, _, hbalance, _⟩
  refine ⟨j, hj, ?_, hamplify⟩
  omega

/-- The compensating zero-normalized-gain phase is forced by every
positive complete nine phase return. The admitted original width/terminal
budget supplies positive total gain, with no actual-entry assumption. -/
theorem nine_phase_return_has_nonproductive_amplification {n : Nat}
    (C : MotifDynamics n) (i : Fin n) (p : Nat) (hp : 0 < p)
    (hphase : (certificateState C i 2 p).1 = i)
    (hInput : (C.frame i).motif = [9]) :
    ∃ j, ∃ hj : j < p,
      (C.edge (certificateState C i 2 j).1).added +
          rightNineCount (C.frame (certificateState C i 2 (j + 1)).1) =
        rightNineCount (C.frame (certificateState C i 2 j).1) ∧
      (centralDefect (rightNineCore
          (C.frame (certificateState C i 2 j).1))).natAbs *
          10 ^ (rightNineCore
            (C.frame (certificateState C i 2 (j + 1)).1)).right.length <
        (centralDefect (rightNineCore
          (C.frame (certificateState C i 2 (j + 1)).1))).natAbs *
          10 ^ (rightNineCore
            (C.frame (certificateState C i 2 j).1)).right.length := by
  let f : Nat → Frame := fun j => C.frame (certificateState C i 2 j).1
  let e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)) :=
    fun j _ => C.edge (certificateState C i 2 j).1
  let g : Nat → Nat := fun j =>
    (C.edge (certificateState C i 2 j).1).added
  let x : Nat → Nat := fun j =>
    (terminalExtra (C.edge (certificateState C i 2 j).1).finish
      (C.frame (certificateState C i 2 j).1).center).toList.length
  have hreturn : f p = f 0 := congrArg C.frame hphase
  have hInitial : (f 0).motif = [9] := hInput
  have hpositive := (motif_phase_terminal_frequency
    C i p hp hphase x (fun _ _ => rfl)).1
  have hbudget := returning_cycle_terminal_budget p f e hreturn g x
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hlen : (f 0).motif.length = 1 := by
    rw [hInitial] <;> rfl
  rw [hlen, Nat.one_mul] at hbudget
  have hgpositive : 0 < budgetSum g p := by omega
  exact returned_nine_core_has_nonproductive_amplification
    p hp f e hreturn hInitial g (fun _ _ => rfl) hgpositive

#print axioms P196.OriginalMotifNineProductiveContraction.nine_productive_core_contracts
#print axioms P196.OriginalMotifNineProductiveContraction.returned_nine_core_has_nonproductive_amplification
#print axioms P196.OriginalMotifNineProductiveContraction.nine_phase_return_has_nonproductive_amplification

end P196.OriginalMotifNineProductiveContraction
