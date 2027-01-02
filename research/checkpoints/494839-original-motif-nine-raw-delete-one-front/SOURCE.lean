import P196.OriginalMotifNineRawCapWindow

/-!
The one-erased-nine long-target branch of the original raw-front projection.
The removed copy is forced by the literal complete right layout. Its flat
clock removes terminalExtra, so the next target coefficient comes from
a real fourth input transition. The following full edge supplies its own
closed nine-loop low carry; no residual cut state is identified with it.
Short targets remain a separate branch. No finite table or return exclusion
is asserted. This source is uncompiled.
-/
namespace P196.OriginalMotifNineRawDeleteOneFront

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifPortBalance
open P196.OriginalMotifNineRightCore
open P196.OriginalMotifNineCapWindow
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

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

private theorem path_head {s t : State} {q : Nat} {xs ys : List Nat}
    (hp : PairPath s (q :: xs) ys t) :
    ∃ u zs, Transition s q u ∧
      ys = emit s q u.high :: zs ∧ PairPath u xs zs t := by
  cases hp with
  | cons he ht => exact ⟨_, _, he, rfl, ht⟩

private theorem empty_path_data {s t : State} {ys : List Nat}
    (hp : PairPath s [] ys t) : ys = [] ∧ s = t := by
  cases hp
  exact ⟨rfl, rfl⟩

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

private theorem one_nine_prefix_exact (y : Nat) (S R : List Nat) (r : Nat)
    (hy : y ≠ 9) (hStop : ∀ U : List Nat, R ≠ 9 :: U)
    (hWhole : 9 :: y :: S = motifPower [9] r ++ R) :
    r = 1 ∧ R = y :: S := by
  cases r with
  | zero =>
    change 9 :: y :: S = R at hWhole
    exact False.elim (hStop (y :: S) hWhole.symm)
  | succ r =>
    change 9 :: y :: S = 9 :: (motifPower [9] r ++ R) at hWhole
    have hTail := (List.cons.inj hWhole).2
    cases r with
    | zero =>
      change y :: S = R at hTail
      exact ⟨rfl, hTail.symm⟩
    | succ r =>
      change y :: S = 9 :: (motifPower [9] r ++ R) at hTail
      exact False.elim (hy (List.cons.inj hTail).1)

/-- One visible removed nine has the actual next high/low split.
A long target forces one genuine transition beyond the original window. -/
theorem nine_raw_delete_one_front {a b c : Frame}
    (e : MotifEdge a b) (eNext : MotifEdge b c)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (hNextOutput : eNext.outMotif = [9])
    (q0 q1 q2 y : Nat) (R S : List Nat)
    (hRight : a.right = q0 :: q1 :: q2 :: R)
    (hOutput : e.outRight = 9 :: y :: S) (hy : y ≠ 9)
    (hLong : 3 ≤ b.right.length) :
    e.overflow = 0 ∧ e.rightAdded = 1 ∧
      terminalExtra e.finish a.center = none ∧
      b.center = terminalCenter e.finish a.center ∧
      capWidth b + 2 = capWidth a ∧
      (capWidth b : Int) - (capWidth a : Int) = -2 ∧
      ∃ (s1 s2 u v : State) (q3 : Nat) (R1 Z1 : List Nat)
        (highDigit lowDigit : Nat),
        R = q3 :: R1 ∧
        Transition e.port q0 s1 ∧ Transition s1 q1 s2 ∧
        Transition s2 q2 u ∧ Transition u q3 v ∧
        PairPath v R1 Z1 e.finish ∧
        rawThreeOutput e.overflow e.port.low (q0 % 10)
          q1 q2 s2.high u.high = [9, y, highDigit + lowDigit] ∧
        e.outRight =
          9 :: y :: (highDigit + lowDigit) :: emit u q3 v.high :: Z1 ∧
        b.right = y :: (highDigit + lowDigit) :: emit u q3 v.high :: Z1 ∧
        e.port.low ≤ 1 ∧ q0 % 10 ≤ 8 ∧
        q0 = q0 % 10 + 10 * (1 - e.port.low) ∧
        q1 ≤ 18 ∧ q2 ≤ 18 ∧ q3 ≤ 18 ∧
        s2.high ≤ 1 ∧ u.high ≤ 1 ∧ v.high ≤ 1 ∧
        (q2 + u.high) / 10 = s2.high ∧
        (q3 + v.high) / 10 = u.high ∧
        highDigit ≤ 9 ∧ lowDigit ≤ 9 ∧
        highDigit = (q2 + u.high) % 10 ∧
        lowDigit = (q2 + (q1 + (1 - e.port.low)) / 10) % 10 ∧
        u.overflow = 0 ∧ u.low ≤ 1 ∧
        emit u q3 v.high =
          (q3 + u.low) % 10 + (q3 + v.high) % 10 ∧
        emit u q3 v.high ≤ 18 ∧
        eNext.port.low ≤ 1 ∧ y % 10 ≤ 8 ∧
        y = y % 10 + 10 * (1 - eNext.port.low) ∧
        Terminal e.finish a.center := by
  have hMotifOutput : e.outMotif = [9] := by
    simpa only [hBridge, hTarget, List.append_nil, List.nil_append] using
      e.bridge_layout.symm
  have hWhole : 9 :: y :: (S ++ (terminalExtra e.finish a.center).toList) =
      motifPower [9] e.rightAdded ++ b.right := by
    simpa only [hBridge, hTarget, hOutput, List.nil_append,
      List.cons_append] using e.right_layout
  obtain ⟨hGain, hTargetRight⟩ :=
    one_nine_prefix_exact y (S ++ (terminalExtra e.finish a.center).toList)
      b.right e.rightAdded hy hTargetCore hWhole
  have hFlat := (nine_core_right_birth e hInput hMotifOutput hBridge
    hSourceCore (by omega : 0 < e.rightAdded)).1
  have hPortOverflow : e.port.overflow = e.overflow := by
    simpa only [initial] using path_overflow e.prefixPath
  have hFinishOverflow : e.finish.overflow = 0 :=
    (path_overflow e.suffix).trans (hPortOverflow.trans hFlat)
  have hExtra : terminalExtra e.finish a.center = none := by
    simp only [terminalExtra, hFinishOverflow, if_pos rfl]
  have hRightTarget : b.right = y :: S := by
    rw [hExtra] at hTargetRight
    change b.right = y :: (S ++ []) at hTargetRight
    simpa only [List.append_nil] using hTargetRight
  obtain ⟨s1, s2, u, Y, Z, hY, h0, h1, h2, hTail, hYZ, _hLength,
    _hOverflow, hLow, hx, hFront, _hLow1, hq1, hq2, hk1, hk2,
    _hHigh1, hHigh2, hUOverflow, hULow, _hDelayLower, _hDelayUpper,
    _hOutputBounds, hTerminal, hCenter, _hCount, _hStrict, _hAll,
    _hDebt, _hWeightLower, _hWeightUpper⟩ :=
      nine_raw_cap_window_sound e hInput hTarget hBridge hSourceCore
        hTargetCore q0 q1 q2 R hRight
  let first : Nat := 2 * (q0 % 10) + e.port.low + (q1 + s2.high) / 10
  let second : Nat := (q1 + (1 - e.port.low)) % 10 + (q1 + s2.high) % 10
  let highDigit : Nat := (q2 + u.high) % 10
  let lowDigit : Nat := (q2 + (q1 + (1 - e.port.low)) / 10) % 10
  have hY' : Y = [first, second, highDigit + lowDigit] := by
    simpa only [rawThreeOutput, first, second, highDigit, lowDigit,
      hFlat, if_pos rfl, Nat.add_comm] using hY
  have hSplit : e.outRight = first :: second :: (highDigit + lowDigit) :: Z := by
    simpa only [hY', List.cons_append, List.nil_append] using hYZ
  have hWord : first :: second :: (highDigit + lowDigit) :: Z =
      9 :: y :: S := hSplit.symm.trans hOutput
  have hFirst : first = 9 := (List.cons.inj hWord).1
  have hWordTail := (List.cons.inj hWord).2
  have hSecond : second = y := (List.cons.inj hWordTail).1
  have hS : S = (highDigit + lowDigit) :: Z :=
    (List.cons.inj hWordTail).2.symm
  have hRaw : rawThreeOutput e.overflow e.port.low (q0 % 10)
      q1 q2 s2.high u.high = [9, y, highDigit + lowDigit] := by
    have h := hY.symm.trans hY'
    simpa only [hFirst, hSecond] using h
  have hRightTwo : b.right = y :: (highDigit + lowDigit) :: Z := by
    simpa only [hS] using hRightTarget
  have hUFlat : u.overflow = 0 := hUOverflow.trans hFlat
  have hWidth := edge_right_cap_width e hTarget hBridge
  have hWidth2 : capWidth b + 2 = capWidth a := by omega
  have hDebt : (capWidth b : Int) - (capWidth a : Int) = -2 := by omega
  refine ⟨hFlat, hGain, hExtra, hCenter, hWidth2, hDebt, ?_⟩
  cases R with
  | nil =>
    obtain ⟨hZ, _hFinish⟩ := empty_path_data hTail
    have hLength : b.right.length = 2 := by
      simp only [hRightTwo, hZ, List.length_cons, List.length_nil]
    omega
  | cons q3 R1 =>
    obtain ⟨v, Z1, h3, hZ, hResidual⟩ := path_head hTail
    have hTargetWord :
        b.right = y :: (highDigit + lowDigit) :: emit u q3 v.high :: Z1 := by
      simpa only [hZ] using hRightTwo
    have hFullOutput : e.outRight =
        9 :: y :: (highDigit + lowDigit) :: emit u q3 v.high :: Z1 := by
      simpa only [hFirst, hSecond, hZ] using hSplit
    have hHighBound := Nat.mod_lt (q2 + u.high) (by decide : 0 < 10)
    have hLowBound := Nat.mod_lt
      (q2 + (q1 + (1 - e.port.low)) / 10) (by decide : 0 < 10)
    have hHighDigit : highDigit ≤ 9 := by
      dsimp [highDigit]
      omega
    have hLowDigit : lowDigit ≤ 9 := by
      dsimp [lowDigit]
      omega
    have hThird : emit u q3 v.high =
        (q3 + u.low) % 10 + (q3 + v.high) % 10 := by
      simp only [emit, hUFlat, if_pos rfl]
    have hThirdLow := Nat.mod_lt (q3 + u.low) (by decide : 0 < 10)
    have hThirdHigh := Nat.mod_lt (q3 + v.high) (by decide : 0 < 10)
    have hThirdBound : emit u q3 v.high ≤ 18 := by
      rw [hThird]
      omega
    have hNextLoop : PairPath eNext.port [9] [9] eNext.port := by
      simpa only [hTarget, hNextOutput] using eNext.loop
    have hNextSuffix := eNext.suffix
    rw [hTargetWord] at hNextSuffix
    obtain ⟨vNext, VNext, hNextStep, _hNextWord, _hNextTail⟩ :=
      path_head hNextSuffix
    obtain ⟨hNextLow, hNextX, hNextFront⟩ :=
      strict_front_low hNextLoop hNextStep hy
    exact ⟨s1, s2, u, v, q3, R1, Z1, highDigit, lowDigit,
      rfl, h0, h1, h2, h3, hResidual, hRaw, hFullOutput, hTargetWord,
      hLow, hx, hFront, hq1, hq2, h3.1, hk1, hk2, h3.2.2.1,
      hHigh2, h3.2.2.2.1, hHighDigit, hLowDigit, rfl, rfl,
      hUFlat, hULow, hThird, hThirdBound,
      hNextLow, hNextX, hNextFront, hTerminal⟩

#print axioms P196.OriginalMotifNineRawDeleteOneFront.nine_raw_delete_one_front

end P196.OriginalMotifNineRawDeleteOneFront
