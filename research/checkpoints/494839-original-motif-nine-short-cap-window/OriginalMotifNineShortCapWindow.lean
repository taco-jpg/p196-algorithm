import P196.OriginalMotifNineCapWindow
import P196.OriginalMotifNineCoreBirth

/-!
Complete ordinary suffix observations, including input right caps of
length zero, one and two. The actual Terminal contribution and true
center remain separate from the ordinary PairPath output. No virtual
ordinary transition is supplied for a center coefficient.

A productive stripped nine edge is flat by the existing CoreBirth
endpoint. This closes the all-nine branch when the entire ordinary
suffix has been observed: no extra removed copy can be hidden in the
terminal contribution. The three short-input alternatives retain the
actual full intermediate State and original finish. This is source-only;
no fixed-P53 table, bounded-cap invariant or returned-cycle exclusion is
proved. Private path/power adapters are literal prior-source reuse,
with exact donor status recorded in the packet.
-/
namespace P196.OriginalMotifNineShortCapWindow

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineRightCore
open P196.OriginalMotifNineCapWindow
open P196.OriginalMotifNineCoreBirth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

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

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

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

private theorem path_at_most_two {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) (hLength : xs.length ≤ 2) :
    (xs = [] ∧ ys = [] ∧ t = s) ∨
    (∃ q : Nat, xs = [q] ∧ Transition s q t ∧
      ys = [emit s q t.high]) ∨
    (∃ q0 q1 : Nat, ∃ u : State,
      xs = [q0, q1] ∧ Transition s q0 u ∧ Transition u q1 t ∧
        ys = [emit s q0 u.high, emit u q1 t.high]) := by
  cases xs with
  | nil =>
    obtain ⟨hy, hst⟩ := empty_path_data hp
    exact Or.inl ⟨rfl, hy, hst.symm⟩
  | cons q R =>
    obtain ⟨u, Y, he, hy, hTail⟩ := path_head hp
    cases R with
    | nil =>
      obtain ⟨hY, hut⟩ := empty_path_data hTail
      apply Or.inr
      apply Or.inl
      refine ⟨q, rfl, ?_, ?_⟩
      · simpa only [hut] using he
      · simpa only [hY, hut] using hy
    | cons q1 rest =>
      have hRest : rest = [] := by
        have hZero : rest.length = 0 := by
          simp only [List.length_cons] at hLength
          omega
        exact List.length_eq_zero.mp hZero
      subst rest
      obtain ⟨v, Z, he1, hY, hTail1⟩ := path_head hTail
      obtain ⟨hZ, hvt⟩ := empty_path_data hTail1
      apply Or.inr
      apply Or.inr
      refine ⟨q, q1, u, rfl, he, ?_, ?_⟩
      · simpa only [hvt] using he1
      · simpa only [hY, hZ, hvt] using hy

/-- The entire ordinary suffix determines the exact removed-nine count.
The original terminal contribution remains in the residual output. -/
theorem nine_full_cap_observation {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R) :
    e.rightAdded = observedNines e.outRight ∧
      e.rightAdded ≤ a.right.length ∧
      b.right = observedCore e.outRight ++
        (terminalExtra e.finish a.center).toList ∧
      capWidth b + 2 * e.rightAdded = capWidth a + e.overflow ∧
      (capWidth b : Int) - (capWidth a : Int) =
        observedWeight e.overflow e.outRight := by
  have hOutput : e.outMotif = [9] := by
    simpa only [hBridge, hTarget, List.nil_append, List.append_nil]
      using e.bridge_layout.symm
  have hWhole : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [9] e.rightAdded ++ b.right := by
    simpa only [hBridge, hTarget, List.nil_append] using e.right_layout
  have hObs := nine_output_prefix_split e.outRight
    (terminalExtra e.finish a.center).toList b.right e.rightAdded
    hTargetCore hWhole
  have hCount : e.rightAdded = observedNines e.outRight := by
    by_cases hAll : observedCore e.outRight = []
    · by_cases hZero : e.rightAdded = 0
      · have hBound := hObs.1
        omega
      · have hPositive : 0 < e.rightAdded := by omega
        have hFlat := (nine_core_right_birth e hInput hOutput hBridge
          hSourceCore hPositive).1
        have hPort := path_overflow e.prefixPath
        change e.port.overflow = e.overflow at hPort
        have hFinish : e.finish.overflow = e.overflow :=
          (path_overflow e.suffix).trans hPort
        have hExtra : terminalExtra e.finish a.center = none := by
          simp only [terminalExtra, hFinish, hFlat, if_pos rfl]
        have hRest := (hObs.2.2 hAll).2.2
        have hLength := congrArg List.length hRest
        simp only [hExtra, Option.toList, List.length_nil,
          List.length_append, power_length, List.length_cons,
          Nat.add_zero, Nat.one_mul] at hLength
        have hBound := hObs.1
        omega
    · exact (hObs.2.1 hAll).1
  have hResidual : b.right = observedCore e.outRight ++
      (terminalExtra e.finish a.center).toList := by
    by_cases hAll : observedCore e.outRight = []
    · have hRest := (hObs.2.2 hAll).2.2
      have hRest' : (terminalExtra e.finish a.center).toList = b.right := by
        simpa only [hCount, Nat.sub_self, motifPower, List.nil_append]
          using hRest
      simpa only [hAll, List.nil_append] using hRest'.symm
    · exact (hObs.2.1 hAll).2
  have hSplit : e.outRight =
      motifPower [9] (observedNines e.outRight) ++
        observedCore e.outRight :=
    (right_nine_core_spec (⟨[], [9], e.outRight, none⟩ : Frame)).1
  have hLength := congrArg List.length hSplit
  simp only [List.length_append, power_length, List.length_cons,
    List.length_nil, Nat.add_zero, Nat.one_mul] at hLength
  have hPathLength := path_length e.suffix
  have hBound : e.rightAdded ≤ a.right.length := by omega
  have hWidth := edge_right_cap_width e hTarget hBridge
  refine ⟨hCount, hBound, hResidual, hWidth, ?_⟩
  dsimp [observedWeight]
  omega

/-- Exhaustive terminal-aware observations for zero, one or two ordinary
input coefficients. The possible terminal output is not a new ordinary
Transition; the full original Terminal and true center remain explicit. -/
theorem nine_short_cap_sound {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hTarget : b.motif = [9])
    (hBridge : e.bridge = [])
    (hSourceCore : a.right.head? ≠ some 9)
    (hTargetCore : ∀ R : List Nat, b.right ≠ 9 :: R)
    (hShort : a.right.length ≤ 2) :
    e.rightAdded = observedNines e.outRight ∧
      e.rightAdded ≤ 2 ∧ capWidth a ≤ 5 ∧ capWidth b ≤ 6 ∧
      b.right = observedCore e.outRight ++
        (terminalExtra e.finish a.center).toList ∧
      b.center = terminalCenter e.finish a.center ∧
      Terminal e.finish a.center ∧
      (capWidth b : Int) - (capWidth a : Int) =
        observedWeight e.overflow e.outRight ∧
      ((a.right = [] ∧ e.outRight = [] ∧ e.finish = e.port) ∨
       (∃ q : Nat, a.right = [q] ∧ Transition e.port q e.finish ∧
         e.outRight = [emit e.port q e.finish.high]) ∨
       (∃ q0 q1 : Nat, ∃ u : State,
         a.right = [q0, q1] ∧ Transition e.port q0 u ∧
           Transition u q1 e.finish ∧
           e.outRight = [emit e.port q0 u.high, emit u q1 e.finish.high])) := by
  obtain ⟨hCount, hGain, hResidual, hWidth, hWeight⟩ :=
    nine_full_cap_observation e hInput hTarget hBridge hSourceCore hTargetCore
  have hCenter : a.center.toList.length ≤ 1 := by
    cases hc : a.center <;>
      simp only [hc, Option.toList, List.length_nil, List.length_cons] <;> omega
  have hInputWidth : capWidth a ≤ 5 := by
    dsimp [capWidth]
    omega
  have hOverflow := e.start_valid
  have hTargetWidth : capWidth b ≤ 6 := by omega
  exact ⟨hCount, by omega, hInputWidth, hTargetWidth, hResidual,
    e.center_layout.symm, e.terminal, hWeight,
    path_at_most_two e.suffix hShort⟩

#print axioms P196.OriginalMotifNineShortCapWindow.nine_full_cap_observation
#print axioms P196.OriginalMotifNineShortCapWindow.nine_short_cap_sound

end P196.OriginalMotifNineShortCapWindow
