import P196.OriginalMotifNineCapWindowReset

/-!
Three actual original suffix transitions projected to raw coefficient data.
The two optional digit coordinates in the old local table are replaced by
their sum. This source proves the symbolic original-transition formulas;
it does not check that table, infer a returned digit-split history, or
supply a cap-size bound.

Both visible strict-output and all-nine reset branches retain the whole
unobserved PairPath, original finish and true center. The cut state is
not identified with the next motif-loop port. Input caps with fewer than
three ordinary coefficients remain outside this three-cell observation.

Four private adapters are literal qualified reuse from NineRightDefect,
NineReturnSigns and CycleBudget. CapWindow and Reset are reviewed
source-only parents. This source is uncompiled and outside Native35.
-/
namespace P196.OriginalMotifNineRawCapWindow

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifPortBalance
open P196.OriginalMotifNineRightCore
open P196.OriginalMotifNineCapWindow
open P196.OriginalMotifNineCapWindowReset
open P196.OriginalMotifNineCoreBirth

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

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    simp only [motifPower, List.length_append, ih, Nat.mul_succ]
    omega

/-- Raw three-output formula. Here c is the original loop low carry,
x is the first strict coefficient modulo ten, q and q2 are the next two
raw coefficients, and k and k2 are the actual reverse carries after them. -/
def rawThreeOutput (g c x q q2 k k2 : Nat) : List Nat :=
  let l := 1 - c
  let h := (q + k) / 10
  let ln := (q + l) / 10
  let lo := (q + l) % 10
  let hi := (q + k) % 10
  let lo2 := (q2 + ln) % 10
  let hi2 := (q2 + k2) % 10
  [if g = 0 then 2*x + c + h else x + 10*c,
   if g = 0 then lo + hi else lo + (x + h),
   if g = 0 then lo2 + hi2 else lo2 + hi]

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

private theorem observed_strict_count (Y : List Nat)
    (hLength : Y.length = 3) (hStrict : observedCore Y ≠ []) :
    observedNines Y ≤ 2 := by
  have hSplit : Y = motifPower [9] (observedNines Y) ++ observedCore Y :=
    (right_nine_core_spec (⟨[], [9], Y, none⟩ : Frame)).1
  have hLengths := congrArg List.length hSplit
  simp only [List.length_append, power_length, List.length_cons,
    List.length_nil, Nat.add_zero, Nat.one_mul] at hLengths
  have hCore : (observedCore Y).length ≠ 0 := by
    intro hz
    exact hStrict (List.length_eq_zero.mp hz)
  omega

private theorem three_raw_emission
    {s s1 s2 u : State} {q0 q1 q2 : Nat}
    (hLoop : PairPath s [9] [9] s) (hStrict : q0 ≠ 9)
    (h0 : Transition s q0 s1) (h1 : Transition s1 q1 s2)
    (h2 : Transition s2 q2 u) :
    s.low ≤ 1 ∧ q0 % 10 ≤ 8 ∧
      q0 = q0 % 10 + 10 * (1 - s.low) ∧
      s1.low = 1 - s.low ∧
      q1 ≤ 18 ∧ q2 ≤ 18 ∧ s2.high ≤ 1 ∧ u.high ≤ 1 ∧
      s1.high = (q1 + s2.high) / 10 ∧
      (q2 + u.high) / 10 = s2.high ∧
      [emit s q0 s1.high, emit s1 q1 s2.high, emit s2 q2 u.high] =
        rawThreeOutput s.overflow s.low (q0 % 10)
          q1 q2 s2.high u.high := by
  have hComplement := singleton_nine_loop_carries hLoop
  have hq0 := h0.1
  have hb0 := h0.2.2.1
  have hh0 := h0.2.2.2.1
  have hLow : s.low ≤ 1 := by omega
  have hx : q0 % 10 ≤ 8 := by omega
  have hFront : q0 = q0 % 10 + 10 * (1 - s.low) := by omega
  have hRemLow : (q0 + s.low) % 10 = q0 % 10 + s.low := by omega
  have hRemHigh : (q0 + s1.high) % 10 = q0 % 10 + s1.high := by omega
  have hLow1 := congrArg State.low h0.2.2.2.2
  change s1.low = (q0 + s.low) / 10 at hLow1
  have hLow1' : s1.low = 1 - s.low := by omega
  have hLow2 := congrArg State.low h1.2.2.2.2
  change s2.low = (q1 + s1.low) / 10 at hLow2
  have hLow2' : s2.low = (q1 + (1 - s.low)) / 10 := by
    simpa only [hLow1'] using hLow2
  have hHigh1 : s1.high = (q1 + s2.high) / 10 := h1.2.2.2.1.symm
  have hOverflow1 := congrArg State.overflow h0.2.2.2.2
  change s1.overflow = s.overflow at hOverflow1
  have hOverflow2 := congrArg State.overflow h1.2.2.2.2
  change s2.overflow = s1.overflow at hOverflow2
  refine ⟨hLow, hx, hFront, hLow1', h1.1, h2.1,
    h1.2.2.1, h2.2.2.1, hHigh1, h2.2.2.2.1, ?_⟩
  unfold rawThreeOutput
  dsimp only
  by_cases hg : s.overflow = 0
  · have hg1 : s1.overflow = 0 := hOverflow1.trans hg
    have hg2 : s2.overflow = 0 := hOverflow2.trans hg1
    have hy0 : emit s q0 s1.high =
        2 * (q0 % 10) + s.low + (q1 + s2.high) / 10 := by
      unfold emit
      rw [if_pos hg, hRemLow, hRemHigh, hHigh1]
      omega
    have hy1 : emit s1 q1 s2.high =
        (q1 + (1 - s.low)) % 10 + (q1 + s2.high) % 10 := by
      simp only [emit, if_pos hg1, hLow1']
    have hy2 : emit s2 q2 u.high =
        (q2 + (q1 + (1 - s.low)) / 10) % 10 +
          (q2 + u.high) % 10 := by
      simp only [emit, if_pos hg2, hLow2']
    simp only [if_pos hg, hy0, hy1, hy2]
  · have hg1 : s1.overflow ≠ 0 := by
      intro hz
      exact hg (hOverflow1.symm.trans hz)
    have hg2 : s2.overflow ≠ 0 := by
      intro hz
      exact hg1 (hOverflow2.symm.trans hz)
    obtain ⟨hLoopStep, _⟩ := singleton_loop_data hLoop
    have hd0 := congrArg State.delay hLoopStep.2.2.2.2
    change s.delay =
      (if s.overflow = 0 then (-1 : Int)
        else Int.ofNat ((9 + s.high) % 10)) at hd0
    have hDelay0 : s.delay.toNat = 9 * s.low := by
      rw [hd0, if_neg hg]
      change (9 + s.high) % 10 = 9 * s.low
      omega
    have hd1 := congrArg State.delay h0.2.2.2.2
    change s1.delay =
      (if s.overflow = 0 then (-1 : Int)
        else Int.ofNat ((q0 + s1.high) % 10)) at hd1
    have hDelay1 : s1.delay.toNat = q0 % 10 + s1.high := by
      rw [hd1, if_neg hg]
      change (q0 + s1.high) % 10 = q0 % 10 + s1.high
      exact hRemHigh
    have hd2 := congrArg State.delay h1.2.2.2.2
    change s2.delay =
      (if s1.overflow = 0 then (-1 : Int)
        else Int.ofNat ((q1 + s2.high) % 10)) at hd2
    have hDelay2 : s2.delay.toNat = (q1 + s2.high) % 10 := by
      rw [hd2, if_neg hg1] <;> rfl
    have hy0 : emit s q0 s1.high = q0 % 10 + 10 * s.low := by
      unfold emit
      rw [if_neg hg, hRemLow, hDelay0]
      omega
    have hy1 : emit s1 q1 s2.high =
        (q1 + (1 - s.low)) % 10 +
          (q0 % 10 + (q1 + s2.high) / 10) := by
      simp only [emit, if_neg hg1, hLow1', hDelay1, hHigh1]
    have hy2 : emit s2 q2 u.high =
        (q2 + (q1 + (1 - s.low)) / 10) % 10 +
          (q1 + s2.high) % 10 := by
      simp only [emit, if_neg hg2, hLow2', hDelay2]
    simp only [if_neg hg, hy0, hy1, hy2]

/-- The actual three-cell output has the raw graph formulas, with the full
original residual path, terminal and center. A visible strict coefficient
fixes a zero/one/two-nine removal; an all-nine window keeps any additional
removal in the arbitrary tail and has debt at most -6. -/
theorem nine_raw_cap_window_sound {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (q0 q1 q2 : Nat) (R : List Nat)
    (hRight : a.right = q0 :: q1 :: q2 :: R) :
    ∃ (s1 s2 u : State) (Y Z : List Nat),
      Y = rawThreeOutput e.overflow e.port.low (q0 % 10)
        q1 q2 s2.high u.high ∧
      Transition e.port q0 s1 ∧ Transition s1 q1 s2 ∧
      Transition s2 q2 u ∧ PairPath u R Z e.finish ∧
      e.outRight = Y ++ Z ∧ Y.length = 3 ∧
      e.overflow ≤ 1 ∧ e.port.low ≤ 1 ∧ q0 % 10 ≤ 8 ∧
      q0 = q0 % 10 + 10 * (1 - e.port.low) ∧
      s1.low = 1 - e.port.low ∧
      q1 ≤ 18 ∧ q2 ≤ 18 ∧ s2.high ≤ 1 ∧ u.high ≤ 1 ∧
      s1.high = (q1 + s2.high) / 10 ∧
      (q2 + u.high) / 10 = s2.high ∧
      u.overflow = e.overflow ∧ u.low ≤ 1 ∧
      (-1 : Int) ≤ u.delay ∧ u.delay ≤ 9 ∧
      (∀ q ∈ Y, q ≤ 18) ∧
      Terminal e.finish a.center ∧
      b.center = terminalCenter e.finish a.center ∧
      observedNines Y ≤ e.rightAdded ∧
      (observedCore Y ≠ [] →
        e.rightAdded = observedNines Y ∧ observedNines Y ≤ 2 ∧
        b.right = observedCore Y ++
          (Z ++ (terminalExtra e.finish a.center).toList) ∧
        (capWidth b : Int) - (capWidth a : Int) =
          observedWeight e.overflow Y ∧
        (0 < observedNines Y →
          e.overflow = 0 ∧
            ((e.port.low = 0 ∧ a.right.head? = some 14) ∨
              (e.port.low = 1 ∧ a.right.head? = some 4)))) ∧
      (observedCore Y = [] →
        Y = [9, 9, 9] ∧ e.overflow = 0 ∧
        ((e.port.low = 0 ∧ a.right.head? = some 14) ∨
          (e.port.low = 1 ∧ a.right.head? = some 4)) ∧
        3 ≤ e.rightAdded ∧ capWidth b + 6 ≤ capWidth a ∧
        observedWeight e.overflow Y = -6 ∧
        Z ++ (terminalExtra e.finish a.center).toList =
          motifPower [9] (e.rightAdded - 3) ++ b.right) ∧
      (capWidth b : Int) - (capWidth a : Int) ≤
        observedWeight e.overflow Y ∧
      (-6 : Int) ≤ observedWeight e.overflow Y ∧
      observedWeight e.overflow Y ≤ 1 := by
  have hOutput : e.outMotif = [9] := by
    simpa only [hBridge, hTarget, List.append_nil, List.nil_append] using
      e.bridge_layout.symm
  have hLoop : PairPath e.port [9] [9] e.port := by
    simpa only [hInput, hOutput] using e.loop
  have hStrict : q0 ≠ 9 := by
    intro hq
    apply hSourceCore
    rw [hRight, hq] <;> rfl
  obtain ⟨u, Y, Z, hPrefix, hSuffix, hSplit, hLength, _hBound,
    hOverflow, hLow, _hHigh, hDelayLower, hDelayUpper,
    _hInputBounds, hOutputBounds, hTerminal, hCenter,
    hCount, hVisible, hAll, hWeight, hWeightLower, hWeightUpper⟩ :=
      nine_cap_window_sound e hTarget hBridge hTargetCore 3
  rw [hRight] at hPrefix hSuffix hLength
  change PairPath e.port [q0, q1, q2] Y u at hPrefix
  change PairPath u R Z e.finish at hSuffix
  change Y.length = 3 at hLength
  obtain ⟨s1, Y1, h0, hY0, hTail1⟩ := path_head hPrefix
  obtain ⟨s2, Y2, h1, hY1, hTail2⟩ := path_head hTail1
  obtain ⟨u3, Y3, h2, hY2, hTail3⟩ := path_head hTail2
  obtain ⟨hNil, hCut⟩ := empty_path_data hTail3
  have h2' : Transition s2 q2 u := by
    simpa only [hCut] using h2
  have hY : Y =
      [emit e.port q0 s1.high, emit s1 q1 s2.high, emit s2 q2 u.high] := by
    rw [hY0, hY1, hY2, hNil, hCut] <;> rfl
  obtain ⟨hPortLow, hX, hFront, hLow1, hq1, hq2, hk, hk2,
    hReverse1, hReverse2, hRaw⟩ :=
      three_raw_emission hLoop hStrict h0 h1 h2'
  have hPortOverflow : e.port.overflow = e.overflow := by
    simpa only [initial] using path_overflow e.prefixPath
  have hFormula : Y = rawThreeOutput e.overflow e.port.low (q0 % 10)
      q1 q2 s2.high u.high := by
    rw [hY]
    simpa only [hPortOverflow] using hRaw
  refine ⟨s1, s2, u, Y, Z, hFormula, h0, h1, h2', hSuffix,
    hSplit, hLength, e.start_valid, hPortLow, hX, hFront, hLow1,
    hq1, hq2, hk, hk2, hReverse1, hReverse2,
    hOverflow, hLow, hDelayLower, hDelayUpper, hOutputBounds,
    hTerminal, hCenter, hCount, ?_, ?_, hWeight, ?_, hWeightUpper⟩
  · intro hStrictOutput
    obtain ⟨hEqual, hResidual, hDebt⟩ := hVisible hStrictOutput
    refine ⟨hEqual, observed_strict_count Y hLength hStrictOutput,
      hResidual, hDebt, ?_⟩
    intro hPositive
    have hGain : 0 < e.rightAdded := by omega
    exact nine_core_right_birth e hInput hOutput hBridge hSourceCore hGain
  · intro hAllNine
    obtain ⟨hFlat, hAlias, hGain, hDrop⟩ :=
      nine_all_nine_prefix_reset e hInput hTarget hBridge
        hSourceCore hTargetCore Y Z hSplit hAllNine (by omega)
    obtain ⟨hNineWord, hNines, hResidual⟩ := hAll hAllNine
    have hNines3 : observedNines Y = 3 := by omega
    have hWord : Y = [9, 9, 9] := by
      rw [hNines3] at hNineWord
      exact hNineWord
    refine ⟨hWord, hFlat, hAlias, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · dsimp [observedWeight]
      omega
    · simpa only [hNines3] using hResidual
  · omega

#print axioms P196.OriginalMotifNineRawCapWindow.rawThreeOutput
#print axioms P196.OriginalMotifNineRawCapWindow.nine_raw_cap_window_sound

end P196.OriginalMotifNineRawCapWindow
