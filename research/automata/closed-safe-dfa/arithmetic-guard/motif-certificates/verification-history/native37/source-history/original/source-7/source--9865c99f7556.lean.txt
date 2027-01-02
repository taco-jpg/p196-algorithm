import P196.OriginalMotifNineProductiveContraction

/-!
Exact full-cap inward drift at zero right gain for original singleton-nine
edges. The inner value ledger includes the entire suffix, true center,
terminal output and overflow delay. Sign crossing is allowed.

A strictly amplifying zero-normalized-gain phase in a complete returned
nine path must therefore switch defect sign. This is a necessary full-return
restriction, not a complete singleton-nine exclusion or an actual196 claim.

The list/value/loop adapters are credited literal copies from qualified
NineReturnSigns and the reviewed ProductiveContraction successor. The new
cap ledger and sign-switch arguments are below. The latter supplier remains
source-only pending fresh native qualification.
SOURCE_ONLY_UNCOMPILED. No compiler, native endpoint, or finite grid.
-/
namespace P196.OriginalMotifNineInwardDrift

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifPortBalance (portDelay transition_mass_balance)
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifNineReturnSigns
open P196.OriginalMotifNineRightCore
open P196.OriginalMotifNineProductiveContraction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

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

private theorem nine_port_delay {s : State}
    (hp : PairPath s [9] [9] s) :
    portDelay s = if s.overflow = 0 then 0 else 9 * s.low := by
  have hc := singleton_nine_loop_carries hp
  obtain ⟨he, _⟩ := singleton_loop_data hp
  have hd := congrArg State.delay he.2.2.2.2
  change s.delay =
    (if s.overflow = 0 then -1 else Int.ofNat ((9 + s.high) % 10)) at hd
  by_cases ho : s.overflow = 0
  · simp only [portDelay, if_pos ho]
  · rw [if_neg ho] at hd
    have hn := congrArg Int.toNat hd
    change s.delay.toNat = (9 + s.high) % 10 at hn
    have hq : (9 + s.high) % 10 = 9 * s.low := by omega
    simp only [portDelay, if_neg ho, hn, hq]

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

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

private def capOutput (t : State) (X : List Nat) (c : Option Nat) : Word :=
  ⟨X ++ (terminalExtra t c).toList, terminalCenter t c⟩

private theorem cap_width_flat {s t : State} {R X : List Nat}
    (hp : PairPath s R X t) (c : Option Nat) (ho : s.overflow = 0) :
    width (capOutput t X c) = width (⟨R, c⟩ : Word) := by
  have hlen := path_length hp
  have ht : t.overflow = 0 := (path_overflow hp).trans ho
  cases c <;>
    simp only [capOutput, inner_width, terminalExtra, terminalCenter,
      if_pos ht, Option.map, Option.toList, Option.map_none, Option.map_some,
      Option.toList_none, Option.toList_some, List.length_nil,
      List.length_cons, List.length_append, Nat.add_zero] <;> omega

private theorem cap_width_growth {s t : State} {R X : List Nat}
    (hp : PairPath s R X t) (c : Option Nat) (ho : s.overflow ≠ 0) :
    width (capOutput t X c) = width (⟨R, c⟩ : Word) + 1 := by
  have hlen := path_length hp
  have ht : t.overflow ≠ 0 := by
    intro hz
    exact ho ((path_overflow hp).symm.trans hz)
  cases c <;>
    simp only [capOutput, inner_width, terminalExtra, terminalCenter,
      if_neg ht, Option.map, Option.toList, Option.map_none, Option.map_some,
      Option.toList_none, Option.toList_some, List.length_nil,
      List.length_cons, List.length_append, Nat.add_zero] <;> omega

private theorem cap_output_outer (t : State) (q : Nat)
    (X : List Nat) (c : Option Nat) :
    V (capOutput t (q :: X) c) =
      q + 10 * V (capOutput t X c) +
        q * 10 ^ (width (capOutput t X c) + 1) := by
  simpa only [capOutput, List.cons_append] using
    outer_value q (X ++ (terminalExtra t c).toList) (terminalCenter t c)

private theorem two_outer_power (q : Nat) (R : List Nat) (c : Option Nat) :
    10 ^ width (⟨q :: R, c⟩ : Word) =
      100 * 10 ^ width (⟨R, c⟩ : Word) := by
  rw [outer_width]
  simp only [Nat.pow_succ]
  omega

private theorem digit_extension_bound (B H x y : Nat)
    (hH : H < B) (hx : x < 10) (hy : y < 10) :
    y + 10 * H + 10 * B * x < 100 * B := by
  have hx9 : x ≤ 9 := by omega
  have hm := Nat.mul_le_mul_left (10 * B) hx9
  have he : (10 * B) * 9 = 90 * B := by omega
  rw [he] at hm
  omega

private theorem cap_flat_value {s t : State} {R X : List Nat}
    (hp : PairPath s R X t) :
    ∀ c : Option Nat, Terminal t c → s.overflow = 0 →
      ∃ H : Nat, H < 10 ^ width (⟨R, c⟩ : Word) ∧
        V (capOutput t X c) + 10 ^ width (⟨R, c⟩ : Word) * s.high =
          V (⟨R, c⟩ : Word) + s.low + H := by
  induction hp with
  | nil s =>
    intro c hc ho
    cases c with
    | none =>
      refine ⟨0, by decide, ?_⟩
      have hh : s.low = s.high := hc.2
      simpa only [capOutput, terminalExtra, terminalCenter, if_pos ho,
        Option.map, Option.toList, Option.map_none, Option.toList_none, List.nil_append,
        V_eq_listValue, fullCoefficients, List.reverse_nil, listValue,
        width, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add,
        Nat.add_zero] using hh.symm
    | some v =>
      have hh : (v + s.low) / 10 = s.high := hc.2.2.2
      have hm := Nat.mod_add_div (v + s.low) 10
      rw [hh] at hm
      refine ⟨(v + s.low) % 10, ?_, ?_⟩
      · change (v + s.low) % 10 < 10
        exact Nat.mod_lt _ (by decide)
      · simp only [capOutput, terminalExtra, terminalCenter, if_pos ho,
          Option.map, Option.toList, Option.map_some, Option.toList_none, Option.toList_some,
          List.nil_append, V_eq_listValue, fullCoefficients,
          List.reverse_nil, List.append_nil, listValue, width,
          List.length_cons, List.length_nil, Nat.pow_zero, Nat.pow_succ,
          Nat.one_mul, Nat.mul_zero, Nat.add_zero]
        omega
  | @cons s t u q xs ys he ht ih =>
    intro c hc ho
    have hto0 := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hto0
    have hto : t.overflow = 0 := hto0.trans ho
    obtain ⟨H, hH, hbalance⟩ := ih c hc hto
    have hlo := congrArg State.low he.2.2.2.2
    change t.low = (q + s.low) / 10 at hlo
    have hlow := Nat.mod_add_div (q + s.low) 10
    rw [← hlo] at hlow
    have hhigh := Nat.mod_add_div (q + t.high) 10
    rw [he.2.2.2.1] at hhigh
    have hten := congrArg (fun n : Nat => 10 * n) hbalance
    have hhighScaled := congrArg
      (fun n : Nat => 10 * 10 ^ width (⟨xs, c⟩ : Word) * n) hhigh
    have hout := cap_output_outer u (emit s q t.high) ys c
    rw [cap_width_flat ht c hto] at hout
    refine ⟨(q + t.high) % 10 + 10 * H +
      10 * 10 ^ width (⟨xs, c⟩ : Word) * ((q + s.low) % 10), ?_, ?_⟩
    · rw [two_outer_power]
      exact digit_extension_bound _ _ _ _ hH
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    · rw [hout, outer_value, two_outer_power]
      have hscale (r : Nat) :
          r * (10 ^ width (⟨xs, c⟩ : Word) * 10) =
            10 * (10 ^ width (⟨xs, c⟩ : Word) * r) := by
        calc
          r * (10 ^ width (⟨xs, c⟩ : Word) * 10) =
              (10 ^ width (⟨xs, c⟩ : Word) * 10) * r := Nat.mul_comm _ _
          _ = (10 * 10 ^ width (⟨xs, c⟩ : Word)) * r := by
            rw [Nat.mul_comm (10 ^ width (⟨xs, c⟩ : Word)) 10]
          _ = 10 * (10 ^ width (⟨xs, c⟩ : Word) * r) := Nat.mul_assoc _ _ _
      have hhundred : (10 * 10 ^ width (⟨xs, c⟩ : Word)) * 10 =
          100 * 10 ^ width (⟨xs, c⟩ : Word) := by omega
      simp only [Nat.pow_succ, emit, if_pos ho, Nat.mul_add, Nat.add_mul]
      rw [hscale ((q + s.low) % 10), hscale ((q + t.high) % 10), hscale q]
      simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] at hhighScaled
      rw [hhundred] at hhighScaled
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hten hhighScaled ⊢
      omega

private theorem cap_growth_value {s t : State} {R X : List Nat}
    (hp : PairPath s R X t) :
    ∀ c : Option Nat, Terminal t c → s.overflow ≠ 0 →
      ∃ H : Nat, H < 10 ^ width (⟨R, c⟩ : Word) ∧
        V (capOutput t X c) + 10 ^ width (⟨R, c⟩ : Word) * s.high =
          V (⟨R, c⟩ : Word) + s.low + portDelay s +
            10 ^ width (⟨R, c⟩ : Word) * portDelay s + 10 * H := by
  induction hp with
  | nil s =>
    intro c hc ho
    cases c with
    | none =>
      refine ⟨0, by decide, ?_⟩
      have hh : s.low = s.high := hc.2
      simp only [capOutput, terminalExtra, terminalCenter, if_neg ho,
        Option.map, Option.toList, Option.map_none, Option.toList_none, Option.toList_some,
        List.nil_append, V_eq_listValue, fullCoefficients,
        List.reverse_nil, List.append_nil, listValue, width,
        List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.mul_zero,
        Nat.zero_add, Nat.add_zero, portDelay, if_neg ho]
      omega
    | some v =>
      have hh : (v + s.low) / 10 = s.high := hc.2.2.2
      have hm := Nat.mod_add_div (v + s.low) 10
      rw [hh] at hm
      refine ⟨(v + s.low) % 10, ?_, ?_⟩
      · change (v + s.low) % 10 < 10
        exact Nat.mod_lt _ (by decide)
      · simp only [capOutput, terminalExtra, terminalCenter, if_neg ho,
          Option.map, Option.toList, Option.map_some, Option.toList_none, Option.toList_some,
          List.nil_append, V_eq_listValue, fullCoefficients,
          List.reverse_cons, List.reverse_nil, List.append_nil,
          List.cons_append, listValue, width, List.length_cons,
          List.length_nil, Nat.pow_zero, Nat.pow_succ, Nat.one_mul,
          Nat.mul_zero, Nat.add_zero, portDelay, if_neg ho]
        omega
  | @cons s t u q xs ys he ht ih =>
    intro c hc ho
    have hto := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hto
    have htn : t.overflow ≠ 0 := by
      intro hz
      exact ho (hto.symm.trans hz)
    obtain ⟨H, hH, hbalance⟩ := ih c hc htn
    have hlo := congrArg State.low he.2.2.2.2
    change t.low = (q + s.low) / 10 at hlo
    have hlow := Nat.mod_add_div (q + s.low) 10
    rw [← hlo] at hlow
    have hhigh := Nat.mod_add_div (q + t.high) 10
    rw [he.2.2.2.1] at hhigh
    have hdelay := congrArg State.delay he.2.2.2.2
    change t.delay =
      (if s.overflow = 0 then -1 else Int.ofNat ((q + t.high) % 10))
        at hdelay
    rw [if_neg ho] at hdelay
    have hdNat := congrArg Int.toNat hdelay
    change t.delay.toNat = (q + t.high) % 10 at hdNat
    have hd : portDelay t = (q + t.high) % 10 := by
      simp only [portDelay, if_neg htn, hdNat]
    rw [hd] at hbalance
    have hten := congrArg (fun n : Nat => 10 * n) hbalance
    have hhighScaled := congrArg
      (fun n : Nat => 10 * 10 ^ width (⟨xs, c⟩ : Word) * n) hhigh
    have hout := cap_output_outer u (emit s q t.high) ys c
    rw [cap_width_growth ht c htn] at hout
    have hem : emit s q t.high =
        (q + s.low) % 10 + portDelay s := by
      simp only [emit, portDelay, if_neg ho]
    refine ⟨(q + t.high) % 10 + 10 * H +
      10 * 10 ^ width (⟨xs, c⟩ : Word) * ((q + s.low) % 10), ?_, ?_⟩
    · rw [two_outer_power]
      exact digit_extension_bound _ _ _ _ hH
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    · rw [hout, outer_value, two_outer_power]
      have hscale (r d : Nat) :
          r * (10 ^ width (⟨xs, c⟩ : Word) * d) =
            d * (10 ^ width (⟨xs, c⟩ : Word) * r) := by
        calc
          r * (10 ^ width (⟨xs, c⟩ : Word) * d) =
              (10 ^ width (⟨xs, c⟩ : Word) * d) * r := Nat.mul_comm _ _
          _ = (d * 10 ^ width (⟨xs, c⟩ : Word)) * r := by
            rw [Nat.mul_comm (10 ^ width (⟨xs, c⟩ : Word)) d]
          _ = d * (10 ^ width (⟨xs, c⟩ : Word) * r) := Nat.mul_assoc _ _ _
      have hpower : (10 ^ width (⟨xs, c⟩ : Word) * 10) * 10 =
          10 ^ width (⟨xs, c⟩ : Word) * 100 := by omega
      have hhundred : (10 * 10 ^ width (⟨xs, c⟩ : Word)) * 10 =
          100 * 10 ^ width (⟨xs, c⟩ : Word) := by omega
      simp only [Nat.pow_succ, hem, Nat.mul_add, Nat.add_mul, hpower]
      rw [hscale ((q + s.low) % 10) 100, hscale (portDelay s) 100,
        hscale q 10]
      simp only [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] at hhighScaled
      rw [hhundred] at hhighScaled
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hten hhighScaled ⊢
      omega

private theorem zero_right_layout {a b : Frame} (e : MotifEdge a b)
    (hbridge : e.bridge = []) (hgain : e.rightAdded = 0) :
    capOutput e.finish e.outRight a.center =
      (⟨b.right, b.center⟩ : Word) ∧ a.right.length ≤ b.right.length := by
  have hr : e.outRight ++ (terminalExtra e.finish a.center).toList =
      b.right := by
    simpa only [hbridge, hgain, motifPower, List.nil_append] using e.right_layout
  have hlen := congrArg List.length hr
  have hp := path_length e.suffix
  refine ⟨?_, ?_⟩
  · unfold capOutput
    rw [hr, e.center_layout]
  · simp only [List.length_append] at hlen
    omega

/-- At zero right gain, the signed defect moves strictly toward the opposite
sector. It may cross zero; neither sign preservation nor a cap bound is asserted. -/
theorem nine_zero_right_gain_inward {a b : Frame}
    (e : MotifEdge a b) (hInput : a.motif = [9])
    (hOutput : e.outMotif = [9]) (hbridge : e.bridge = [])
    (hgain : e.rightAdded = 0) :
    (0 < centralDefect a → centralDefect b < centralDefect a) ∧
      (centralDefect a < 0 → centralDefect a < centralDefect b) := by
  have hloop : PairPath e.port [9] [9] e.port := by
    simpa only [hInput, hOutput] using e.loop
  have hcarries := singleton_nine_loop_carries hloop
  have hsign := nine_preserving_port_defect_sign e hInput hOutput
  have hb : b.motif = [9] := by
    simpa only [hbridge, hOutput, List.append_nil, List.nil_append] using
      e.bridge_layout
  have hout := (zero_right_layout e hbridge hgain).1
  have hA := nine_defect_formula a hInput
  have hB := nine_defect_formula b hb
  by_cases ho : e.port.overflow = 0
  · obtain ⟨H, hH, hbalance⟩ := cap_flat_value
      e.suffix a.center e.terminal ho
    have hw := cap_width_flat e.suffix a.center ho
    rw [hout] at hbalance hw
    rw [hw] at hB
    constructor
    · intro hpos
      have hl : e.port.low = 0 := hsign.1.mpr hpos
      have hh : e.port.high = 1 := by omega
      simp only [hl, hh, Nat.mul_one, Nat.add_zero] at hbalance
      have hv : V (⟨b.right, b.center⟩ : Word) <
          V (⟨a.right, a.center⟩ : Word) := by omega
      have hcast := Int.ofNat_lt.mpr hv
      omega
    · intro hneg
      have hl : e.port.low = 1 := hsign.2.mpr hneg
      have hh : e.port.high = 0 := by omega
      simp only [hl, hh, Nat.mul_zero, Nat.add_zero] at hbalance
      have hv : V (⟨a.right, a.center⟩ : Word) <
          V (⟨b.right, b.center⟩ : Word) := by omega
      have hcast := Int.ofNat_lt.mpr hv
      omega
  · obtain ⟨H, hH, hbalance⟩ := cap_growth_value
      e.suffix a.center e.terminal ho
    have hw := cap_width_growth e.suffix a.center ho
    rw [hout] at hbalance hw
    have hpower : 10 ^ width (⟨b.right, b.center⟩ : Word) =
        10 * 10 ^ width (⟨a.right, a.center⟩ : Word) := by
      rw [hw, Nat.pow_succ, Nat.mul_comm]
    rw [hpower] at hB
    simp only [Int.ofNat_eq_coe, Int.ofNat_mul] at hB
    have hd := nine_port_delay hloop
    rw [if_neg ho] at hd
    constructor
    · intro hpos
      have hl : e.port.low = 0 := hsign.1.mpr hpos
      have hh : e.port.high = 1 := by omega
      have hz : portDelay e.port = 0 := by
        simpa only [hl, Nat.mul_zero] using hd
      simp only [hl, hh, hz, Nat.mul_one, Nat.mul_zero,
        Nat.add_zero] at hbalance
      have hv : V (⟨b.right, b.center⟩ : Word) <
          V (⟨a.right, a.center⟩ : Word) +
            9 * 10 ^ width (⟨a.right, a.center⟩ : Word) := by omega
      have hcast := Int.ofNat_lt.mpr hv
      simp only [Int.ofNat_eq_coe, Int.ofNat_add, Int.ofNat_mul] at hcast
      omega
    · intro hneg
      have hl : e.port.low = 1 := hsign.2.mpr hneg
      have hh : e.port.high = 0 := by omega
      have hz : portDelay e.port = 9 := by
        simpa only [hl, Nat.mul_one] using hd
      simp only [hl, hh, hz, Nat.mul_zero, Nat.add_zero] at hbalance
      have hv : V (⟨a.right, a.center⟩ : Word) +
          9 * 10 ^ width (⟨a.right, a.center⟩ : Word) <
            V (⟨b.right, b.center⟩ : Word) := by omega
      have hcast := Int.ofNat_lt.mpr hv
      simp only [Int.ofNat_eq_coe, Int.ofNat_add, Int.ofNat_mul] at hcast
      omega

/-- A strict increase in the absolute decimal-normalized defect at zero right
gain requires a genuine sign switch. All suffix and terminal data remain in e. -/
theorem nine_zero_right_gain_amplification_switches_sign {a b : Frame}
    (e : MotifEdge a b) (hInput : a.motif = [9])
    (hOutput : e.outMotif = [9]) (hbridge : e.bridge = [])
    (hgain : e.rightAdded = 0)
    (hamplify : (centralDefect a).natAbs * 10 ^ b.right.length <
      (centralDefect b).natAbs * 10 ^ a.right.length) :
    (0 < centralDefect a ∧ centralDefect b < 0) ∨
      (centralDefect a < 0 ∧ 0 < centralDefect b) := by
  have hinward := nine_zero_right_gain_inward e hInput hOutput hbridge hgain
  have hlen := (zero_right_layout e hbridge hgain).2
  have hpow : 10 ^ a.right.length ≤ 10 ^ b.right.length :=
    Nat.pow_le_pow_right (by decide) hlen
  have hforbid : (centralDefect b).natAbs ≤ (centralDefect a).natAbs → False := by
    intro habs
    have hm := Nat.mul_le_mul_right (10 ^ a.right.length) habs
    have hp := Nat.mul_le_mul_left (centralDefect a).natAbs hpow
    have hb := Nat.le_trans hm hp
    omega
  by_cases hpos : 0 < centralDefect a
  · have hi := hinward.1 hpos
    have hn : centralDefect b < 0 := by
      apply Classical.byContradiction
      intro hnot
      have hb : 0 ≤ centralDefect b := by omega
      have ha := Int.natAbs_of_nonneg (by omega : 0 ≤ centralDefect a)
      have hh := Int.natAbs_of_nonneg hb
      apply hforbid
      apply Int.ofNat_le.mp
      rw [ha, hh]
      omega
    exact Or.inl ⟨hpos, hn⟩
  · have hloop : PairPath e.port [9] [9] e.port := by
      simpa only [hInput, hOutput] using e.loop
    have hcarries := singleton_nine_loop_carries hloop
    have hsign := nine_preserving_port_defect_sign e hInput hOutput
    have hl : e.port.low = 1 := by
      by_cases hz : e.port.low = 0
      · exact False.elim (hpos (hsign.1.mp hz))
      · omega
    have hneg : centralDefect a < 0 := hsign.2.mp hl
    have hi := hinward.2 hneg
    have hp : 0 < centralDefect b := by
      apply Classical.byContradiction
      intro hnot
      have hb : centralDefect b ≤ 0 := by omega
      have ha := Int.ofNat_natAbs_of_nonpos (by omega : centralDefect a ≤ 0)
      have hh := Int.ofNat_natAbs_of_nonpos hb
      apply hforbid
      apply Int.ofNat_le.mp
      rw [ha, hh]
      omega
    exact Or.inr ⟨hneg, hp⟩

/-- Every positive-total-gain complete returned nine path has a zero-normalized-
gain sign switch. The gain equality is in the original frame coordinates. -/
theorem returned_nine_core_has_zero_gain_sign_switch
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (gOriginal : Nat → Nat)
    (hgOriginal : ∀ j (hj : j < p), gOriginal j = (e j hj).added)
    (hpositive : 0 < budgetSum gOriginal p) :
    ∃ j, ∃ hj : j < p,
      (e j hj).added + rightNineCount (f (j + 1)) = rightNineCount (f j) ∧
      ((0 < centralDefect (rightNineCore (f j)) ∧
          centralDefect (rightNineCore (f (j + 1))) < 0) ∨
        (centralDefect (rightNineCore (f j)) < 0 ∧
          0 < centralDefect (rightNineCore (f (j + 1))))) := by
  obtain ⟨j, hj, hzeroBalance, hamplify⟩ :=
    returned_nine_core_has_nonproductive_amplification
      p hp f e hreturn hInitial gOriginal hgOriginal hpositive
  obtain ⟨v, hreturnV, hframe, hfields, hbudget⟩ :=
    returned_nine_right_core p hp f e hreturn hInitial
  rcases hfields j hj with ⟨_, _, _, _, _, _, _, _, hbalance, _⟩
  have hzero : (v j hj).added = 0 := by omega
  have hsplit := (v j hj).added_split
  have hright : (v j hj).rightAdded = 0 := by omega
  have hr := returning_cycle_rigid_left p
    (fun n => rightNineCore (f n)) v hreturnV j hj
  have hi : (rightNineCore (f j)).motif = [9] :=
    (hframe j (Nat.le_of_lt hj)).2.1
  have ht : (rightNineCore (f (j + 1))).motif = [9] :=
    (hframe (j + 1) (by omega)).2.1
  have ho : (v j hj).outMotif = [9] := hr.2.2.2.1.trans ht
  exact ⟨j, hj, hzeroBalance,
    nine_zero_right_gain_amplification_switches_sign
      (v j hj) hi ho hr.2.1 hright hamplify⟩

#print axioms P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_inward
#print axioms P196.OriginalMotifNineInwardDrift.nine_zero_right_gain_amplification_switches_sign
#print axioms P196.OriginalMotifNineInwardDrift.returned_nine_core_has_zero_gain_sign_switch

end P196.OriginalMotifNineInwardDrift
