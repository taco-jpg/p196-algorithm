import P196.OriginalMotifNineRawCapWindow

/-!
The non-erasing ordinary branch of the finite raw-front projection.
Every carry and emitted coefficient comes from the supplied original
MotifEdge. The literal residual PairPath, true terminal and target center
remain explicit. The following complete edge supplies its own closed
nine loop; the first suffix cut is not identified with that next port.

The source's second coefficient may have any valid decimal split.
The target split supplied here is the actual high-output/low-output
split. No finite potential table, calendar coverage, cap bound or
returned-cycle exclusion is asserted. This source is uncompiled.
Three private path/loop adapters are literal credited RawCap reuse.
-/
namespace P196.OriginalMotifNineRawRetainedFront

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifPortBalance
open P196.OriginalMotifNineRightCore
open P196.OriginalMotifNineCapWindow
open P196.OriginalMotifNineCapWindowReset
open P196.OriginalMotifNineCoreBirth
open P196.OriginalMotifNineRawCapWindow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

private theorem path_head {s t : State} {q : Nat} {xs ys : List Nat}
    (hp : PairPath s (q :: xs) ys t) :
    ∃ u zs, Transition s q u ∧
      ys = emit s q u.high :: zs ∧ PairPath u xs zs t := by
  cases hp with
  | cons he ht => exact ⟨_, _, he, rfl, ht⟩

private theorem strict_head_layout (y : Nat) (S R : List Nat) (r : Nat)
    (hy : y ≠ 9)
    (hWhole : y :: S = motifPower [9] r ++ R) :
    r = 0 ∧ R = y :: S := by
  cases r with
  | zero =>
    change y :: S = R at hWhole
    exact ⟨rfl, hWhole.symm⟩
  | succ r =>
    change y :: S = 9 :: (motifPower [9] r ++ R) at hWhole
    exact False.elim (hy (List.cons.inj hWhole).1)

private theorem strict_front_low {s t : State} {q : Nat}
    (hLoop : PairPath s [9] [9] s)
    (he : Transition s q t) (hq : q ≠ 9) :
    s.low ≤ 1 ∧ q % 10 ≤ 8 ∧
      q = q % 10 + 10 * (1 - s.low) := by
  have hComplement := singleton_nine_loop_carries hLoop
  have hBound := he.1
  have hHigh := he.2.2.1
  have hCarry := he.2.2.2.1
  exact ⟨by omega, by omega, by omega⟩

/-- A surviving first ordinary output fixes one actual target split.
The following original edge supplies the target loop-low bit. -/
theorem nine_raw_retained_front {a b c : Frame}
    (e : MotifEdge a b) (eNext : MotifEdge b c)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (hNextOutput : eNext.outMotif = [9])
    (q0 q1 q2 : Nat) (R : List Nat)
    (hRight : a.right = q0 :: q1 :: q2 :: R)
    (y : Nat) (S : List Nat)
    (hOutput : e.outRight = y :: S) (hy : y ≠ 9) :
    ∃ (s1 s2 u : State) (Z : List Nat)
      (highDigit lowDigit third : Nat),
      Transition e.port q0 s1 ∧
      Transition s1 q1 s2 ∧ Transition s2 q2 u ∧
      PairPath u R Z e.finish ∧
      e.outRight = y :: (highDigit + lowDigit) :: third :: Z ∧
      e.rightAdded = 0 ∧
      b.right = y :: (highDigit + lowDigit) :: third ::
        (Z ++ (terminalExtra e.finish a.center).toList) ∧
      e.overflow ≤ 1 ∧ e.port.low ≤ 1 ∧
      q0 % 10 ≤ 8 ∧ q1 ≤ 18 ∧ q2 ≤ 18 ∧
      s2.high ≤ 1 ∧ u.high ≤ 1 ∧
      (q2 + u.high) / 10 = s2.high ∧
      highDigit ≤ 9 ∧ lowDigit ≤ 9 ∧ third ≤ 18 ∧
      highDigit = (if e.overflow = 0 then (q1 + s2.high) % 10
        else q0 % 10 + (q1 + s2.high) / 10) ∧
      lowDigit = (q1 + (1 - e.port.low)) % 10 ∧
      third = (if e.overflow = 0 then
        (q2 + (q1 + (1 - e.port.low)) / 10) % 10 +
          (q2 + u.high) % 10
        else (q2 + (q1 + (1 - e.port.low)) / 10) % 10 +
          (q1 + s2.high) % 10) ∧
      eNext.port.low ≤ 1 ∧ y % 10 ≤ 8 ∧
      y = y % 10 + 10 * (1 - eNext.port.low) ∧
      (e.overflow = 0 →
        y = 2 * (q0 % 10) + e.port.low + (q1 + s2.high) / 10) ∧
      (e.overflow = 1 →
        y % 10 = q0 % 10 ∧ eNext.port.low = 1 - e.port.low) ∧
      Terminal e.finish a.center ∧
      b.center = terminalCenter e.finish a.center ∧
      (capWidth b : Int) - (capWidth a : Int) = (e.overflow : Int) := by
  obtain ⟨s1, s2, u, Y, Z, hY, h0, h1, h2, hTail, hYZ, _hLength,
    hOverflow, hLow, hx, _hFront, _hLow1, hq1, hq2, hk1, hk2,
    _hHigh1, hHigh2, _hUOverflow, _hULow, _hDelayLower, _hDelayUpper,
    hOutputBounds, hTerminal, hCenter, _hCount, _hStrict, _hAll,
    _hDebt, _hWeightLower, _hWeightUpper⟩ :=
      nine_raw_cap_window_sound e hInput hTarget hBridge hSourceCore
        hTargetCore q0 q1 q2 R hRight
  let first : Nat := if e.overflow = 0 then
    2 * (q0 % 10) + e.port.low + (q1 + s2.high) / 10
    else q0 % 10 + 10 * e.port.low
  let highDigit : Nat := if e.overflow = 0 then (q1 + s2.high) % 10
    else q0 % 10 + (q1 + s2.high) / 10
  let lowDigit : Nat := (q1 + (1 - e.port.low)) % 10
  let third : Nat := if e.overflow = 0 then
    (q2 + (q1 + (1 - e.port.low)) / 10) % 10 +
      (q2 + u.high) % 10
    else (q2 + (q1 + (1 - e.port.low)) / 10) % 10 +
      (q1 + s2.high) % 10
  have hY' : Y = [first, highDigit + lowDigit, third] := by
    by_cases hg : e.overflow = 0
    · simpa only [rawThreeOutput, first, highDigit, lowDigit, third,
        if_pos hg, Nat.add_comm] using hY
    · simpa only [rawThreeOutput, first, highDigit, lowDigit, third,
        if_neg hg, Nat.add_comm] using hY
  have hSplit : e.outRight = first :: (highDigit + lowDigit) :: third :: Z := by
    simpa only [hY', List.cons_append, List.nil_append] using hYZ
  have hFirst : first = y := (List.cons.inj (hSplit.symm.trans hOutput)).1
  have hFirstStrict : first ≠ 9 := by
    intro h
    exact hy (hFirst.symm.trans h)
  have hWhole : first :: ((highDigit + lowDigit) :: third ::
      (Z ++ (terminalExtra e.finish a.center).toList)) =
      motifPower [9] e.rightAdded ++ b.right := by
    have h := e.right_layout
    simpa only [hBridge, hTarget, hSplit, List.nil_append,
      List.cons_append] using h
  obtain ⟨hGain, hRightTarget⟩ :=
    strict_head_layout first ((highDigit + lowDigit) :: third ::
      (Z ++ (terminalExtra e.finish a.center).toList))
      b.right e.rightAdded hFirstStrict hWhole
  have hTargetWord : b.right = y :: (highDigit + lowDigit) :: third ::
      (Z ++ (terminalExtra e.finish a.center).toList) := by
    simpa only [hFirst] using hRightTarget
  have hNextLoop : PairPath eNext.port [9] [9] eNext.port := by
    simpa only [hTarget, hNextOutput] using eNext.loop
  have hNextSuffix := eNext.suffix
  rw [hTargetWord] at hNextSuffix
  obtain ⟨v, V, hNextStep, _hNextWord, _hNextTail⟩ := path_head hNextSuffix
  obtain ⟨hNextLow, hNextX, hNextFront⟩ :=
    strict_front_low hNextLoop hNextStep hy
  have hHighDigit : highDigit ≤ 9 := by
    have hh : (q1 + s2.high) / 10 ≤ 1 := by omega
    by_cases hg : e.overflow = 0
    · simp only [highDigit, if_pos hg] <;> omega
    · simp only [highDigit, if_neg hg] <;> omega
  have hLowDigit : lowDigit ≤ 9 := by
    dsimp [lowDigit]
    omega
  have hThird : third ≤ 18 := hOutputBounds third (by simp [hY'])
  have hFlat : e.overflow = 0 →
      y = 2 * (q0 % 10) + e.port.low + (q1 + s2.high) / 10 := by
    intro hg
    have h := hFirst
    simpa only [first, if_pos hg] using h.symm
  have hGrowth : e.overflow = 1 →
      y % 10 = q0 % 10 ∧ eNext.port.low = 1 - e.port.low := by
    intro hg
    have hNotFlat : e.overflow ≠ 0 := by omega
    have hyValue : y = q0 % 10 + 10 * e.port.low := by
      simpa only [first, if_neg hNotFlat] using hFirst.symm
    constructor <;> omega
  have hWidth := edge_right_cap_width e hTarget hBridge
  have hWeight : (capWidth b : Int) - (capWidth a : Int) =
      (e.overflow : Int) := by omega
  refine ⟨s1, s2, u, Z, highDigit, lowDigit, third, h0, h1, h2,
    hTail, ?_, hGain, hTargetWord, hOverflow, hLow, hx, hq1, hq2,
    hk1, hk2, hHigh2, hHighDigit, hLowDigit, hThird,
    rfl, rfl, rfl, hNextLow, hNextX, hNextFront, hFlat, hGrowth,
    hTerminal, hCenter, hWeight⟩
  simpa only [hFirst] using hSplit

#print axioms P196.OriginalMotifNineRawRetainedFront.nine_raw_retained_front

end P196.OriginalMotifNineRawRetainedFront
