import P196.OriginalMotifNineRawCapWindow

/-!
The two-erased-nine branch of the original raw-cap projection.
A visible strict third output fixes gain two. Its flat clock removes
terminalExtra, so a long target has two genuine residual transitions;
the zero/one-cell residual cases stay explicit. This does not supply
the missing short-input observation or a finite potential table.
All full caps, the original terminal and the true center are retained.
SOURCE_ONLY_UNCOMPILED. No compiler, native action or grid was run.
-/
namespace P196.OriginalMotifNineRawSuccessor

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCarryBudget
open P196.OriginalMotifNineCoreBirth
open P196.OriginalMotifNineCapWindow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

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

private theorem two_nine_prefix_exact (y : Nat) (S R : List Nat) (r : Nat)
    (hy : y ≠ 9) (hStop : ∀ U : List Nat, R ≠ 9 :: U)
    (hWhole : [9, 9, y] ++ S = motifPower [9] r ++ R) :
    r = 2 ∧ R = y :: S := by
  cases r with
  | zero =>
    change 9 :: 9 :: y :: S = R at hWhole
    exact False.elim (hStop (9 :: y :: S) hWhole.symm)
  | succ r =>
    change 9 :: 9 :: y :: S = 9 :: (motifPower [9] r ++ R) at hWhole
    have hTail := (List.cons.inj hWhole).2
    cases r with
    | zero =>
      change 9 :: y :: S = R at hTail
      exact False.elim (hStop (y :: S) hTail.symm)
    | succ r =>
      change 9 :: y :: S = 9 :: (motifPower [9] r ++ R) at hTail
      have hLast := (List.cons.inj hTail).2
      cases r with
      | zero =>
        change y :: S = R at hLast
        exact ⟨rfl, hLast.symm⟩
      | succ r =>
        change y :: S = 9 :: (motifPower [9] r ++ R) at hLast
        exact False.elim (hy (List.cons.inj hLast).1)

private theorem three_output_cut
    {s t : State} {q0 q1 q2 y : Nat} {R Z : List Nat}
    (hp : PairPath s (q0 :: q1 :: q2 :: R) (9 :: 9 :: y :: Z) t) :
    ∃ s1 s2 u : State,
      Transition s q0 s1 ∧ Transition s1 q1 s2 ∧ Transition s2 q2 u ∧
      emit s q0 s1.high = 9 ∧ emit s1 q1 s2.high = 9 ∧
      emit s2 q2 u.high = y ∧ PairPath u R Z t := by
  obtain ⟨s1, A, h0, hOut0, hTail0⟩ := path_head hp
  have hA : A = 9 :: y :: Z := (List.cons.inj hOut0).2.symm
  rw [hA] at hTail0
  obtain ⟨s2, B, h1, hOut1, hTail1⟩ := path_head hTail0
  have hB : B = y :: Z := (List.cons.inj hOut1).2.symm
  rw [hB] at hTail1
  obtain ⟨u, C, h2, hOut2, hTail2⟩ := path_head hTail1
  have hC : C = Z := (List.cons.inj hOut2).2.symm
  refine ⟨s1, s2, u, h0, h1, h2,
    (List.cons.inj hOut0).1.symm, (List.cons.inj hOut1).1.symm,
    (List.cons.inj hOut2).1.symm, ?_⟩
  simpa only [hC] using hTail2

theorem nine_delete_two_successor {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (q0 q1 q2 y : Nat) (R Z : List Nat)
    (hRight : a.right = q0 :: q1 :: q2 :: R)
    (hOutput : e.outRight = [9, 9, y] ++ Z) (hy : y ≠ 9) :
    e.overflow = 0 ∧ e.rightAdded = 2 ∧
      terminalExtra e.finish a.center = none ∧
      b.right = y :: Z ∧
      b.center = terminalCenter e.finish a.center ∧
      capWidth b + 4 = capWidth a ∧
      ∃ s1 s2 u : State,
        Transition e.port q0 s1 ∧ Transition s1 q1 s2 ∧
        Transition s2 q2 u ∧
        emit e.port q0 s1.high = 9 ∧ emit s1 q1 s2.high = 9 ∧
        emit s2 q2 u.high = y ∧ PairPath u R Z e.finish ∧
        u.overflow = 0 ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
        Terminal e.finish a.center ∧
        (b.right.length < 3 ↔ R.length < 2) ∧
        ((R = [] ∧ Z = [] ∧ u = e.finish ∧ b.right = [y]) ∨
          (∃ q3 : Nat,
            R = [q3] ∧ Transition u q3 e.finish ∧
            Z = [emit u q3 e.finish.high] ∧
            b.right = [y, emit u q3 e.finish.high]) ∨
          (∃ (q3 q4 : Nat) (R1 : List Nat) (s4 s5 : State) (Z1 : List Nat),
            R = q3 :: q4 :: R1 ∧
            Transition u q3 s4 ∧ Transition s4 q4 s5 ∧
            PairPath s5 R1 Z1 e.finish ∧
            Z = emit u q3 s4.high :: emit s4 q4 s5.high :: Z1 ∧
            b.right = y :: emit u q3 s4.high :: emit s4 q4 s5.high :: Z1 ∧
            q3 ≤ 18 ∧ q4 ≤ 18 ∧ s4.high ≤ 1 ∧ s5.high ≤ 1 ∧
            (q3 + s4.high) / 10 = u.high ∧
            (q4 + s5.high) / 10 = s4.high ∧
            (q3 + u.low) % 10 ≤ 9 ∧ (q3 + s4.high) % 10 ≤ 9 ∧
            emit u q3 s4.high =
              (q3 + u.low) % 10 + (q3 + s4.high) % 10)) := by
  have hMotifOutput : e.outMotif = [9] := by
    simpa only [hBridge, hTarget, List.append_nil, List.nil_append] using
      e.bridge_layout.symm
  have hWhole :
      [9, 9, y] ++ (Z ++ (terminalExtra e.finish a.center).toList) =
        motifPower [9] e.rightAdded ++ b.right := by
    simpa only [hBridge, hTarget, hOutput, List.nil_append,
      List.append_assoc] using e.right_layout
  obtain ⟨hGain, hTargetRight⟩ :=
    two_nine_prefix_exact y (Z ++ (terminalExtra e.finish a.center).toList)
      b.right e.rightAdded hy hTargetCore hWhole
  have hPositive : 0 < e.rightAdded := by omega
  have hFlat := (nine_core_right_birth e hInput hMotifOutput hBridge
    hSourceCore hPositive).1
  have hPortOverflow : e.port.overflow = e.overflow := by
    simpa only [initial] using path_overflow e.prefixPath
  have hFinishOverflow : e.finish.overflow = 0 :=
    (path_overflow e.suffix).trans (hPortOverflow.trans hFlat)
  have hExtra : terminalExtra e.finish a.center = none := by
    simp only [terminalExtra, hFinishOverflow, if_pos rfl]
  have hRightTarget : b.right = y :: Z := by
    rw [hExtra] at hTargetRight
    change b.right = y :: (Z ++ []) at hTargetRight
    simpa only [List.append_nil] using hTargetRight
  have hWidth := edge_right_cap_width e hTarget hBridge
  have hWidth4 : capWidth b + 4 = capWidth a := by omega
  have hp := e.suffix
  rw [hRight, hOutput] at hp
  change PairPath e.port (q0 :: q1 :: q2 :: R) (9 :: 9 :: y :: Z) e.finish at hp
  obtain ⟨s1, s2, u, h0, h1, h2, hEmit0, hEmit1, hEmit2, hSuffix⟩ :=
    three_output_cut hp
  obtain ⟨_, _, _, _, hPortLow⟩ :=
    path_charge_budget e.prefixPath (by change (0 : Nat) ≤ 1; omega)
  have hLow1 := (transition_charge_bounds h0 hPortLow).2.2.1
  have hLow2 := (transition_charge_bounds h1 hLow1).2.2.1
  have hLow := (transition_charge_bounds h2 hLow2).2.2.1
  have hThree :
      PairPath e.port [q0, q1, q2]
        [emit e.port q0 s1.high, emit s1 q1 s2.high, emit s2 q2 u.high] u :=
    PairPath.cons h0 (PairPath.cons h1 (PairPath.cons h2 (PairPath.nil u)))
  have hOverflow : u.overflow = 0 :=
    (path_overflow hThree).trans (hPortOverflow.trans hFlat)
  have hLengths := path_length hSuffix
  have hShort : b.right.length < 3 ↔ R.length < 2 := by
    rw [hRightTarget]
    simp only [List.length_cons]
    omega
  refine ⟨hFlat, hGain, hExtra, hRightTarget, e.center_layout.symm, hWidth4,
    s1, s2, u, h0, h1, h2, hEmit0, hEmit1, hEmit2, hSuffix,
    hOverflow, hLow, h2.2.2.1, e.terminal, hShort, ?_⟩
  cases R with
  | nil =>
    obtain ⟨hZ, hEnd⟩ := empty_path_data hSuffix
    left
    refine ⟨rfl, hZ, hEnd, ?_⟩
    simpa only [hZ] using hRightTarget
  | cons q3 R1 =>
    obtain ⟨s4, Z1, h3, hZ, hTail⟩ := path_head hSuffix
    cases R1 with
    | nil =>
      obtain ⟨hZ1, hEnd⟩ := empty_path_data hTail
      have h3' : Transition u q3 e.finish := by
        simpa only [hEnd] using h3
      have hZ' : Z = [emit u q3 e.finish.high] := by
        simpa only [hZ1, hEnd] using hZ
      right
      left
      refine ⟨q3, rfl, h3', hZ', ?_⟩
      simpa only [hZ'] using hRightTarget
    | cons q4 R2 =>
      obtain ⟨s5, Z2, h4, hZ1, hTail1⟩ := path_head hTail
      have hZ' : Z = emit u q3 s4.high :: emit s4 q4 s5.high :: Z2 := by
        rw [hZ, hZ1]
      have hRight' :
          b.right = y :: emit u q3 s4.high :: emit s4 q4 s5.high :: Z2 := by
        simpa only [hZ'] using hRightTarget
      have hLoMod := Nat.mod_lt (q3 + u.low) (by decide : 0 < 10)
      have hHiMod := Nat.mod_lt (q3 + s4.high) (by decide : 0 < 10)
      have hEmit : emit u q3 s4.high =
          (q3 + u.low) % 10 + (q3 + s4.high) % 10 := by
        simp only [emit, hOverflow, if_pos rfl]
      right
      right
      exact ⟨q3, q4, R2, s4, s5, Z2, rfl, h3, h4, hTail1,
        hZ', hRight', h3.1, h4.1, h3.2.2.1, h4.2.2.1,
        h3.2.2.2.1, h4.2.2.2.1, by omega, by omega, hEmit⟩

#print axioms P196.OriginalMotifNineRawSuccessor.nine_delete_two_successor

end P196.OriginalMotifNineRawSuccessor
