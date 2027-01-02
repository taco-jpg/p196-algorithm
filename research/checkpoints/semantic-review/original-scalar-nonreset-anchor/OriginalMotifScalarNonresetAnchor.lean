import P196.OriginalMotifScalarRightBirthSign

/-!
An actual one-stock nonreset cut of a complete scalar edge has a fixed
original State, a bounded first residual coefficient or true-center
alternative, and the corresponding strict central-defect sign.
No productive-gain hypothesis is added and no alias is inferred.
The complete edge and both original suffix PairPaths remain explicit.

Fifteen value/carry/scalar helpers are copied literally from the admitted
ScalarRightBirthSign source6e1. The head-transition helper is literal
StockPositive7b09 reuse. This is a local interface for the minimum-one
normalization, not a returned-cycle existence or exclusion result.
SOURCE_ONLY_UNCOMPILED. No compiler, grid, native or ref action.
-/
namespace P196.OriginalMotifScalarNonresetAnchor

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCarryBudget
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifZeroDefectCommutation
open P196.OriginalMotifRightPadding
open P196.OriginalMotifScalarRightBirthSign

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

private theorem six_defect_formula (a : Frame) (hm : a.motif = [6]) :
    centralDefect a =
      6 + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
        6 * ((10 ^ width (⟨a.right, a.center⟩ : Word) : Nat) : Int) := by
  unfold centralDefect
  rw [hm]
  change (6 : Int) + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      (10 : Int) ^ width (⟨a.right, a.center⟩ : Word) * 6 =
    6 + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      6 * ((10 ^ width (⟨a.right, a.center⟩ : Word) : Nat) : Int)
  rw [Int.natCast_pow]
  change (6 : Int) + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      (10 : Int) ^ width (⟨a.right, a.center⟩ : Word) * 6 =
    6 + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      6 * (10 : Int) ^ width (⟨a.right, a.center⟩ : Word)
  omega

private theorem twelve_defect_formula (a : Frame) (hm : a.motif = [12]) :
    centralDefect a =
      12 + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
        12 * ((10 ^ width (⟨a.right, a.center⟩ : Word) : Nat) : Int) := by
  unfold centralDefect
  rw [hm]
  change (12 : Int) + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      (10 : Int) ^ width (⟨a.right, a.center⟩ : Word) * 12 =
    12 + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      12 * ((10 ^ width (⟨a.right, a.center⟩ : Word) : Nat) : Int)
  rw [Int.natCast_pow]
  change (12 : Int) + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      (10 : Int) ^ width (⟨a.right, a.center⟩ : Word) * 12 =
    12 + 9 * (V (⟨a.right, a.center⟩ : Word) : Int) -
      12 * (10 : Int) ^ width (⟨a.right, a.center⟩ : Word)
  omega

private theorem suffix_quotient {s t : State} {R X : List Nat}
    (hp : PairPath s R X t) (c : Option Nat) (hc : Terminal t c) :
    (V (⟨R,c⟩ : Word) + s.low) / 10 ^ width (⟨R,c⟩ : Word) = s.high := by
  have h := path_terminal_high hp c hc
  rw [endCarry_value, ← V_eq_listValue] at h
  exact h

private theorem six_cut_positive (a : Frame)
    {s t : State} {X : List Nat}
    (hm : a.motif = [6]) (hp : PairPath s a.right X t)
    (hc : Terminal t a.center) (hl : s.low = 0) (hh : s.high = 1) :
    0 < centralDefect a := by
  have hq := suffix_quotient hp a.center hc
  rw [hl, hh, Nat.add_zero] at hq
  have hd := Nat.mod_add_div (V (⟨a.right,a.center⟩ : Word))
    (10 ^ width (⟨a.right,a.center⟩ : Word))
  rw [hq, Nat.mul_one] at hd
  have hle : 10 ^ width (⟨a.right,a.center⟩ : Word) ≤
      V (⟨a.right,a.center⟩ : Word) := by omega
  have hcast :
      ((10 ^ width (⟨a.right,a.center⟩ : Word) : Nat) : Int) ≤
        (V (⟨a.right,a.center⟩ : Word) : Int) := Int.ofNat_le.mpr hle
  have hV : (0 : Int) ≤ (V (⟨a.right,a.center⟩ : Word) : Int) := by omega
  have hT : (0 : Int) ≤
      ((10 ^ width (⟨a.right,a.center⟩ : Word) : Nat) : Int) := by omega
  rw [six_defect_formula a hm]
  omega

private theorem twelve_cut_negative (a : Frame)
    {s t : State} {X : List Nat}
    (hm : a.motif = [12]) (hp : PairPath s a.right X t)
    (hc : Terminal t a.center) (hl : s.low = 1) (hh : s.high = 0) :
    centralDefect a < 0 := by
  have hq := suffix_quotient hp a.center hc
  rw [hl, hh] at hq
  have hpow : 0 < 10 ^ width (⟨a.right,a.center⟩ : Word) :=
    Nat.pow_pos (by decide)
  have hlt := Nat.lt_of_div_eq_zero hpow hq
  have hcast :
      Int.ofNat (V (⟨a.right,a.center⟩ : Word) + 1) <
        Int.ofNat (10 ^ width (⟨a.right,a.center⟩ : Word)) :=
    Int.ofNat_lt.mpr hlt
  simp only [Int.ofNat_eq_coe, Int.ofNat_add] at hcast
  change (V (⟨a.right,a.center⟩ : Word) : Int) + 1 <
    ((10 ^ width (⟨a.right,a.center⟩ : Word) : Nat) : Int) at hcast
  have hV : (0 : Int) ≤ (V (⟨a.right,a.center⟩ : Word) : Int) := by omega
  rw [twelve_defect_formula a hm]
  omega

private theorem empty_path_end {s t : State} {ys : List Nat}
    (hp : PairPath s [] ys t) : t = s := by
  cases hp
  rfl

private theorem singleton_path_transition {s t : State}
    {q : Nat} {ys : List Nat} (hp : PairPath s [q] ys t) :
    Transition s q t := by
  cases hp with
  | cons he ht =>
    cases ht
    exact he

private theorem head_transition
    {s t : State} {r : Nat} {rs ys : List Nat}
    (hp : PairPath s (r :: rs) ys t) :
    ∃ u : State, Transition s r u := by
  cases hp with
  | cons he ht => exact ⟨_, he⟩

private theorem edge_scalar_port {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (hGrowth : e.overflow = 1) :
    e.port = scalarPort 1 q := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget e.prefixPath (by exact Nat.zero_le 1)
  have ho := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at ho
  rw [hGrowth] at ho
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  exact (scalar_loop_state hp hq hl ho).1

private theorem stock_head_defect (a : Frame) (q : Nat) (R : List Nat)
    (hm : a.motif = [q]) (hR : a.right = q :: R) :
    centralDefect a =
      10 * centralDefect (⟨a.left, [q], R, a.center⟩ : Frame) := by
  let b : Frame := ⟨a.left, [q], R, a.center⟩
  have h := centralDefect_rightPad b
  have hb : rightPad b = a := by
    change (⟨a.left, [q], q :: R, a.center⟩ : Frame) = a
    rw [← hm, ← hR]
  change centralDefect (rightPad b) =
    (10 : Int)^1 * centralDefect b at h
  have hten : (10 : Int)^1 = 10 := by decide
  rw [hb, hten] at h
  exact h

/-- Exact original cut state and residual alternatives, without a productive-gain premise. -/
theorem scalar_single_stock_nonreset_anchor
    {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : a.motif = [q]) (hGrowth : e.overflow = 1)
    (R : List Nat) (hR : a.right = q :: R)
    (u : State) (Y : List Nat)
    (hPre : PairPath e.port [q] [18-q] u)
    (hTail : PairPath u R Y e.finish)
    (hNonreset : u.high ≠ e.port.high) :
    frontStock q a.right = 1 ∧
      ((q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        0 < centralDefect a ∧
        ((∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ 9 ≤ r ∧ r ≤ 18) ∨
         ∃ c : Nat, R = [] ∧ a.center = some c ∧
          c % 2 = 0 ∧ 10 ≤ c ∧ c ≤ 18)) ∨
       (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        centralDefect a < 0 ∧
        ((∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ r ≤ 9) ∨
         ∃ c : Nat, R = [] ∧ a.center = some c ∧
          c % 2 = 0 ∧ c ≤ 8))) := by
  have hs := edge_scalar_port e q hq hm hGrowth
  have he := singleton_path_transition hPre
  have huBound := he.2.2.1
  rcases hq with rfl | rfl
  · have hpHigh : e.port.high = 0 := by
      rw [hs] <;> decide
    have huHigh : u.high = 1 := by omega
    have hState : u = (⟨1, 0, 1, 7, true⟩ : State) := by
      calc
        u = nextState e.port 6 u.high := he.2.2.2.2
        _ = (⟨1, 0, 1, 7, true⟩ : State) := by
          rw [hs, huHigh] <;> decide
    have huLow : u.low = 0 := by simpa only [hState]
    have hCore : 0 <
        centralDefect (⟨a.left, [6], R, a.center⟩ : Frame) :=
      six_cut_positive _ rfl hTail e.terminal huLow huHigh
    have hDefect := stock_head_defect a 6 R hm hR
    have hSign : 0 < centralDefect a := by omega
    have hResidual :
        (∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ 9 ≤ r ∧ r ≤ 18) ∨
        ∃ c : Nat, R = [] ∧ a.center = some c ∧
          c % 2 = 0 ∧ 10 ≤ c ∧ c ≤ 18 := by
      cases hRs : R with
      | nil =>
        have ht : PairPath u [] Y e.finish := by
          simpa only [hRs] using hTail
        have hend := empty_path_end ht
        have hc : Terminal u a.center := by
          simpa only [hend] using e.terminal
        cases hCenter : a.center with
        | none =>
          have hc0 : Terminal u none := by
            simpa only [hCenter] using hc
          have hbad := hc0.2
          change u.low = u.high at hbad
          omega
        | some c =>
          have hc1 : Terminal u (some c) := by
            simpa only [hCenter] using hc
          have hquot : c / 10 = 1 := by
            simpa only [huLow, huHigh, Nat.add_zero] using hc1.2.2.2
          have hLower : 10 ≤ c := by omega
          exact Or.inr ⟨c, hRs, hCenter, hc1.2.2.1, hLower, hc1.2.1⟩
      | cons r rs =>
        have ht : PairPath u (r :: rs) Y e.finish := by
          simpa only [hRs] using hTail
        obtain ⟨v, hv⟩ := head_transition ht
        have hquot := hv.2.2.2.1
        have hvHigh := hv.2.2.1
        have hLower : 9 ≤ r := by omega
        exact Or.inl ⟨r, rs, v, hRs, hv, hLower, hv.1⟩
    have hStock : frontStock 6 a.right = 1 := by
      rw [hR]
      rcases hResidual with ⟨r, rs, v, hRs, hv, hlo, hhi⟩ |
        ⟨c, hRs, hCenter, heven, hlo, hhi⟩
      · rw [hRs]
        have hne : r ≠ 6 := by omega
        simp only [frontStock, if_pos rfl, ite_true, if_neg hne]
      · rw [hRs]
        simp only [frontStock, if_pos rfl, ite_true]
    exact ⟨hStock, Or.inl ⟨rfl, hState, hSign, hResidual⟩⟩
  · have hpHigh : e.port.high = 1 := by
      rw [hs] <;> decide
    have huHigh : u.high = 0 := by omega
    have hState : u = (⟨1, 1, 0, 2, true⟩ : State) := by
      calc
        u = nextState e.port 12 u.high := he.2.2.2.2
        _ = (⟨1, 1, 0, 2, true⟩ : State) := by
          rw [hs, huHigh] <;> decide
    have huLow : u.low = 1 := by simpa only [hState]
    have hCore :
        centralDefect (⟨a.left, [12], R, a.center⟩ : Frame) < 0 :=
      twelve_cut_negative _ rfl hTail e.terminal huLow huHigh
    have hDefect := stock_head_defect a 12 R hm hR
    have hSign : centralDefect a < 0 := by omega
    have hResidual :
        (∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ r ≤ 9) ∨
        ∃ c : Nat, R = [] ∧ a.center = some c ∧
          c % 2 = 0 ∧ c ≤ 8 := by
      cases hRs : R with
      | nil =>
        have ht : PairPath u [] Y e.finish := by
          simpa only [hRs] using hTail
        have hend := empty_path_end ht
        have hc : Terminal u a.center := by
          simpa only [hend] using e.terminal
        cases hCenter : a.center with
        | none =>
          have hc0 : Terminal u none := by
            simpa only [hCenter] using hc
          have hbad := hc0.2
          change u.low = u.high at hbad
          omega
        | some c =>
          have hc1 : Terminal u (some c) := by
            simpa only [hCenter] using hc
          have hquot : (c + 1) / 10 = 0 := by
            simpa only [huLow, huHigh] using hc1.2.2.2
          have hUpper : c ≤ 8 := by omega
          exact Or.inr ⟨c, hRs, hCenter, hc1.2.2.1, hUpper⟩
      | cons r rs =>
        have ht : PairPath u (r :: rs) Y e.finish := by
          simpa only [hRs] using hTail
        obtain ⟨v, hv⟩ := head_transition ht
        have hquot := hv.2.2.2.1
        have hvHigh := hv.2.2.1
        have hUpper : r ≤ 9 := by omega
        exact Or.inl ⟨r, rs, v, hRs, hv, hUpper⟩
    have hStock : frontStock 12 a.right = 1 := by
      rw [hR]
      rcases hResidual with ⟨r, rs, v, hRs, hv, hhi⟩ |
        ⟨c, hRs, hCenter, heven, hhi⟩
      · rw [hRs]
        have hne : r ≠ 12 := by omega
        simp only [frontStock, if_pos rfl, ite_true, if_neg hne]
      · rw [hRs]
        simp only [frontStock, if_pos rfl, ite_true]
    exact ⟨hStock, Or.inr ⟨rfl, hState, hSign, hResidual⟩⟩

#print axioms P196.OriginalMotifScalarNonresetAnchor.scalar_single_stock_nonreset_anchor

end P196.OriginalMotifScalarNonresetAnchor
