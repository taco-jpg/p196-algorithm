import P196.OriginalForwardImage.TransducerLists

/-!
Explicit relative completions of the original four-map post-neutral product.
The starting states are already-started ports, not the original initial ports.
Both six-edge cycles may be repeated arbitrarily, with genuine terminal centers.
Phase A retains the one extra G coefficient 7 and its three downstream emissions.
No preceding-history, literal196, or complete global spatial realization is asserted.
Status at authorship: source-only; native qualification is recorded separately.
-/

namespace P196.OriginalForwardImage.PostNeutralRelativeCompletions

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open Agent104.DFASafety.FinitePrefixCertificate (fullCoefficients)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure Rows where
  u : Word
  g : Word
  f : Word
  e : Word
  d : Word

def repeats (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => xs ++ repeats xs n

/-- An original path from a supplied relative port, including its actual terminal extra. -/
def RelativeStep (s : State) (extra : Option Nat) (w v : Word) : Prop :=
  ∃ ys t, PairPath s w.pairs ys t ∧ Terminal t w.center ∧
    terminalExtra t w.center = extra ∧
    v = ⟨ys ++ extra.toList, terminalCenter t w.center⟩

def Completion (fStart : State) (ugExtra : Option Nat) (r : Rows) : Prop :=
  RelativeStep ⟨1, 1, 0, 9, true⟩ ugExtra r.u r.g ∧
  RelativeStep ⟨0, 0, 1, -1, true⟩ none r.g r.f ∧
  RelativeStep fStart none r.f r.e ∧
  RelativeStep ⟨0, 1, 1, -1, true⟩ none r.e r.d

/-- The condition is on the entire symmetric coefficient word, including its true center. -/
def FullD (w : Word) : Prop :=
  ∀ q ∈ fullCoefficients w, q = 0 ∨ q = 11

def phaseA (n : Nat) : Rows :=
  { u := ⟨repeats [8, 7, 3, 9, 14, 9] n ++ [8, 7, 3, 9, 14], some 2⟩
    g := ⟨repeats [18, 15, 10, 13, 4, 4] n ++ [18, 15, 10, 13, 4, 7], none⟩
    f := ⟨repeats [17, 12, 2, 7, 9, 9] n ++ [17, 12, 2, 7, 9, 14], none⟩
    e := ⟨repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5, 5, 15, 9, 9], none⟩
    d := ⟨repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11, 11, 11, 0, 0], none⟩ }

def phaseB (n : Nat) : Rows :=
  { u := ⟨repeats [3, 7, 8, 9, 14, 9] n ++ [3, 7], none⟩
    g := ⟨repeats [13, 10, 15, 18, 4, 4] n ++ [13, 10], some 14⟩
    f := ⟨repeats [7, 2, 12, 17, 9, 9] n ++ [7, 2], some 10⟩
    e := ⟨repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5], some 0⟩
    d := ⟨repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11], some 0⟩ }

private theorem repeats_length (xs : List Nat) (n : Nat) :
    (repeats xs n).length = xs.length * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repeats, List.length_append, ih, Nat.mul_succ]
    exact Nat.add_comm _ _

private theorem a_u_path (n : Nat) :
    PairPath ⟨1, 1, 0, 9, true⟩
      (repeats [8, 7, 3, 9, 14, 9] n ++ [8, 7, 3, 9, 14])
      (repeats [18, 15, 10, 13, 4, 4] n ++ [18, 15, 10, 13, 4])
      ⟨1, 1, 0, 4, true⟩ := by
  induction n with
  | zero =>
    change PairPath ⟨1, 1, 0, 9, true⟩ [8, 7, 3, 9, 14] [18, 15, 10, 13, 4] ⟨1, 1, 0, 4, true⟩
    refine PairPath.cons (s := ⟨1, 1, 0, 9, true⟩) (t := ⟨1, 0, 0, 8, true⟩) (q := 8) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 0, 8, true⟩) (t := ⟨1, 0, 0, 7, true⟩) (q := 7) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 0, 7, true⟩) (t := ⟨1, 0, 1, 4, true⟩) (q := 3) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 1, 4, true⟩) (t := ⟨1, 0, 1, 0, true⟩) (q := 9) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 1, 0, true⟩) (t := ⟨1, 1, 0, 4, true⟩) (q := 14) (by decide) ?_
    exact PairPath.nil _
  | succ n ih =>
    change PairPath ⟨1, 1, 0, 9, true⟩
      (8 :: 7 :: 3 :: 9 :: 14 :: 9 :: (repeats [8, 7, 3, 9, 14, 9] n ++ [8, 7, 3, 9, 14]))
      (18 :: 15 :: 10 :: 13 :: 4 :: 4 :: (repeats [18, 15, 10, 13, 4, 4] n ++ [18, 15, 10, 13, 4]))
      ⟨1, 1, 0, 4, true⟩
    refine PairPath.cons (s := ⟨1, 1, 0, 9, true⟩) (t := ⟨1, 0, 0, 8, true⟩) (q := 8) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 0, 8, true⟩) (t := ⟨1, 0, 0, 7, true⟩) (q := 7) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 0, 7, true⟩) (t := ⟨1, 0, 1, 4, true⟩) (q := 3) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 1, 4, true⟩) (t := ⟨1, 0, 1, 0, true⟩) (q := 9) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 1, 0, true⟩) (t := ⟨1, 1, 0, 4, true⟩) (q := 14) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 1, 0, 4, true⟩) (t := ⟨1, 1, 0, 9, true⟩) (q := 9) (by decide) ?_
    exact ih

private theorem a_g_path (n : Nat) :
    PairPath ⟨0, 0, 1, -1, true⟩
      (repeats [18, 15, 10, 13, 4, 4] n ++ [18, 15, 10, 13, 4, 7])
      (repeats [17, 12, 2, 7, 9, 9] n ++ [17, 12, 2, 7, 9, 14])
      ⟨0, 0, 0, -1, true⟩ := by
  induction n with
  | zero =>
    change PairPath ⟨0, 0, 1, -1, true⟩ [18, 15, 10, 13, 4, 7] [17, 12, 2, 7, 9, 14] ⟨0, 0, 0, -1, true⟩
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 18) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 10) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 13) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 4) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 7) (by decide) ?_
    exact PairPath.nil _
  | succ n ih =>
    change PairPath ⟨0, 0, 1, -1, true⟩
      (18 :: 15 :: 10 :: 13 :: 4 :: 4 :: (repeats [18, 15, 10, 13, 4, 4] n ++ [18, 15, 10, 13, 4, 7]))
      (17 :: 12 :: 2 :: 7 :: 9 :: 9 :: (repeats [17, 12, 2, 7, 9, 9] n ++ [17, 12, 2, 7, 9, 14]))
      ⟨0, 0, 0, -1, true⟩
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 18) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 10) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 13) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 4) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 4) (by decide) ?_
    exact ih

private theorem a_f_path (n : Nat) :
    PairPath ⟨0, 0, 1, -1, true⟩
      (repeats [17, 12, 2, 7, 9, 9] n ++ [17, 12, 2, 7, 9, 14])
      (repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5, 5, 15, 9, 9])
      ⟨0, 1, 1, -1, true⟩ := by
  induction n with
  | zero =>
    change PairPath ⟨0, 0, 1, -1, true⟩ [17, 12, 2, 7, 9, 14] [15, 5, 5, 15, 9, 9] ⟨0, 1, 1, -1, true⟩
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 17) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 12) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 2) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 7) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 9) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 14) (by decide) ?_
    exact PairPath.nil _
  | succ n ih =>
    change PairPath ⟨0, 0, 1, -1, true⟩
      (17 :: 12 :: 2 :: 7 :: 9 :: 9 :: (repeats [17, 12, 2, 7, 9, 9] n ++ [17, 12, 2, 7, 9, 14]))
      (15 :: 5 :: 5 :: 15 :: 9 :: 9 :: (repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5, 5, 15, 9, 9]))
      ⟨0, 1, 1, -1, true⟩
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 17) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 12) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 2) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 7) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 9) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 9) (by decide) ?_
    exact ih

private theorem a_e_path (n : Nat) :
    PairPath ⟨0, 1, 1, -1, true⟩
      (repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5, 5, 15, 9, 9])
      (repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11, 11, 11, 0, 0])
      ⟨0, 1, 1, -1, true⟩ := by
  induction n with
  | zero =>
    change PairPath ⟨0, 1, 1, -1, true⟩ [15, 5, 5, 15, 9, 9] [11, 11, 11, 11, 0, 0] ⟨0, 1, 1, -1, true⟩
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 5) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 5) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 9) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 9) (by decide) ?_
    exact PairPath.nil _
  | succ n ih =>
    change PairPath ⟨0, 1, 1, -1, true⟩
      (15 :: 5 :: 5 :: 15 :: 9 :: 9 :: (repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5, 5, 15, 9, 9]))
      (11 :: 11 :: 11 :: 11 :: 0 :: 0 :: (repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11, 11, 11, 0, 0]))
      ⟨0, 1, 1, -1, true⟩
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 5) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 5) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 9) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 9) (by decide) ?_
    exact ih

private theorem b_u_path (n : Nat) :
    PairPath ⟨1, 1, 0, 9, true⟩
      (repeats [3, 7, 8, 9, 14, 9] n ++ [3, 7])
      (repeats [13, 10, 15, 18, 4, 4] n ++ [13, 10])
      ⟨1, 0, 0, 7, true⟩ := by
  induction n with
  | zero =>
    change PairPath ⟨1, 1, 0, 9, true⟩ [3, 7] [13, 10] ⟨1, 0, 0, 7, true⟩
    refine PairPath.cons (s := ⟨1, 1, 0, 9, true⟩) (t := ⟨1, 0, 0, 3, true⟩) (q := 3) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 0, 3, true⟩) (t := ⟨1, 0, 0, 7, true⟩) (q := 7) (by decide) ?_
    exact PairPath.nil _
  | succ n ih =>
    change PairPath ⟨1, 1, 0, 9, true⟩
      (3 :: 7 :: 8 :: 9 :: 14 :: 9 :: (repeats [3, 7, 8, 9, 14, 9] n ++ [3, 7]))
      (13 :: 10 :: 15 :: 18 :: 4 :: 4 :: (repeats [13, 10, 15, 18, 4, 4] n ++ [13, 10]))
      ⟨1, 0, 0, 7, true⟩
    refine PairPath.cons (s := ⟨1, 1, 0, 9, true⟩) (t := ⟨1, 0, 0, 3, true⟩) (q := 3) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 0, 3, true⟩) (t := ⟨1, 0, 0, 7, true⟩) (q := 7) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 0, 7, true⟩) (t := ⟨1, 0, 1, 9, true⟩) (q := 8) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 1, 9, true⟩) (t := ⟨1, 0, 1, 0, true⟩) (q := 9) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 0, 1, 0, true⟩) (t := ⟨1, 1, 0, 4, true⟩) (q := 14) (by decide) ?_
    refine PairPath.cons (s := ⟨1, 1, 0, 4, true⟩) (t := ⟨1, 1, 0, 9, true⟩) (q := 9) (by decide) ?_
    exact ih

private theorem b_g_path (n : Nat) :
    PairPath ⟨0, 0, 1, -1, true⟩
      (repeats [13, 10, 15, 18, 4, 4] n ++ [13, 10])
      (repeats [7, 2, 12, 17, 9, 9] n ++ [7, 2])
      ⟨0, 1, 1, -1, true⟩ := by
  induction n with
  | zero =>
    change PairPath ⟨0, 0, 1, -1, true⟩ [13, 10] [7, 2] ⟨0, 1, 1, -1, true⟩
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 13) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 10) (by decide) ?_
    exact PairPath.nil _
  | succ n ih =>
    change PairPath ⟨0, 0, 1, -1, true⟩
      (13 :: 10 :: 15 :: 18 :: 4 :: 4 :: (repeats [13, 10, 15, 18, 4, 4] n ++ [13, 10]))
      (7 :: 2 :: 12 :: 17 :: 9 :: 9 :: (repeats [7, 2, 12, 17, 9, 9] n ++ [7, 2]))
      ⟨0, 1, 1, -1, true⟩
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 13) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 10) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 18) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 4) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 4) (by decide) ?_
    exact ih

private theorem b_f_path (n : Nat) :
    PairPath ⟨0, 1, 0, -1, true⟩
      (repeats [7, 2, 12, 17, 9, 9] n ++ [7, 2])
      (repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5])
      ⟨0, 0, 1, -1, true⟩ := by
  induction n with
  | zero =>
    change PairPath ⟨0, 1, 0, -1, true⟩ [7, 2] [15, 5] ⟨0, 0, 1, -1, true⟩
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 7) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 2) (by decide) ?_
    exact PairPath.nil _
  | succ n ih =>
    change PairPath ⟨0, 1, 0, -1, true⟩
      (7 :: 2 :: 12 :: 17 :: 9 :: 9 :: (repeats [7, 2, 12, 17, 9, 9] n ++ [7, 2]))
      (15 :: 5 :: 5 :: 15 :: 9 :: 9 :: (repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5]))
      ⟨0, 0, 1, -1, true⟩
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 7) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 2) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 12) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 17) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 9) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 9) (by decide) ?_
    exact ih

private theorem b_e_path (n : Nat) :
    PairPath ⟨0, 1, 1, -1, true⟩
      (repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5])
      (repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11])
      ⟨0, 0, 0, -1, true⟩ := by
  induction n with
  | zero =>
    change PairPath ⟨0, 1, 1, -1, true⟩ [15, 5] [11, 11] ⟨0, 0, 0, -1, true⟩
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 5) (by decide) ?_
    exact PairPath.nil _
  | succ n ih =>
    change PairPath ⟨0, 1, 1, -1, true⟩
      (15 :: 5 :: 5 :: 15 :: 9 :: 9 :: (repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5]))
      (11 :: 11 :: 11 :: 11 :: 0 :: 0 :: (repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11]))
      ⟨0, 0, 0, -1, true⟩
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 0, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 0, -1, true⟩) (t := ⟨0, 0, 0, -1, true⟩) (q := 5) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 0, -1, true⟩) (t := ⟨0, 0, 1, -1, true⟩) (q := 5) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 0, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 15) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 9) (by decide) ?_
    refine PairPath.cons (s := ⟨0, 1, 1, -1, true⟩) (t := ⟨0, 1, 1, -1, true⟩) (q := 9) (by decide) ?_
    exact ih

private theorem a_maps (n : Nat) :
    Completion ⟨0, 0, 1, -1, true⟩ (some 7) (phaseA n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨repeats [18, 15, 10, 13, 4, 4] n ++ [18, 15, 10, 13, 4], ⟨1, 1, 0, 4, true⟩, a_u_path n, ?_, rfl, ?_⟩
    · exact (by decide : Terminal ⟨1, 1, 0, 4, true⟩ (some 2))
    · change (⟨repeats [18, 15, 10, 13, 4, 4] n ++ [18, 15, 10, 13, 4, 7], none⟩ : Word) =
        ⟨(repeats [18, 15, 10, 13, 4, 4] n ++ [18, 15, 10, 13, 4]) ++ [7], none⟩
      rw [List.append_assoc]
  · refine ⟨repeats [17, 12, 2, 7, 9, 9] n ++ [17, 12, 2, 7, 9, 14], ⟨0, 0, 0, -1, true⟩, a_g_path n, ?_, rfl, ?_⟩
    · exact (by decide : Terminal ⟨0, 0, 0, -1, true⟩ (none))
    · change (⟨repeats [17, 12, 2, 7, 9, 9] n ++ [17, 12, 2, 7, 9, 14], none⟩ : Word) =
        ⟨(repeats [17, 12, 2, 7, 9, 9] n ++ [17, 12, 2, 7, 9, 14]) ++ [], none⟩
      rw [List.append_nil]
  · refine ⟨repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5, 5, 15, 9, 9], ⟨0, 1, 1, -1, true⟩, a_f_path n, ?_, rfl, ?_⟩
    · exact (by decide : Terminal ⟨0, 1, 1, -1, true⟩ (none))
    · change (⟨repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5, 5, 15, 9, 9], none⟩ : Word) =
        ⟨(repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5, 5, 15, 9, 9]) ++ [], none⟩
      rw [List.append_nil]
  · refine ⟨repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11, 11, 11, 0, 0], ⟨0, 1, 1, -1, true⟩, a_e_path n, ?_, rfl, ?_⟩
    · exact (by decide : Terminal ⟨0, 1, 1, -1, true⟩ (none))
    · change (⟨repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11, 11, 11, 0, 0], none⟩ : Word) =
        ⟨(repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11, 11, 11, 0, 0]) ++ [], none⟩
      rw [List.append_nil]

private theorem b_maps (n : Nat) :
    Completion ⟨0, 1, 0, -1, true⟩ (none) (phaseB n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨repeats [13, 10, 15, 18, 4, 4] n ++ [13, 10], ⟨1, 0, 0, 7, true⟩, b_u_path n, ?_, rfl, ?_⟩
    · exact (by decide : Terminal ⟨1, 0, 0, 7, true⟩ (none))
    · change (⟨repeats [13, 10, 15, 18, 4, 4] n ++ [13, 10], some 14⟩ : Word) =
        ⟨(repeats [13, 10, 15, 18, 4, 4] n ++ [13, 10]) ++ [], some 14⟩
      rw [List.append_nil]
  · refine ⟨repeats [7, 2, 12, 17, 9, 9] n ++ [7, 2], ⟨0, 1, 1, -1, true⟩, b_g_path n, ?_, rfl, ?_⟩
    · exact (by decide : Terminal ⟨0, 1, 1, -1, true⟩ (some 14))
    · change (⟨repeats [7, 2, 12, 17, 9, 9] n ++ [7, 2], some 10⟩ : Word) =
        ⟨(repeats [7, 2, 12, 17, 9, 9] n ++ [7, 2]) ++ [], some 10⟩
      rw [List.append_nil]
  · refine ⟨repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5], ⟨0, 0, 1, -1, true⟩, b_f_path n, ?_, rfl, ?_⟩
    · exact (by decide : Terminal ⟨0, 0, 1, -1, true⟩ (some 10))
    · change (⟨repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5], some 0⟩ : Word) =
        ⟨(repeats [15, 5, 5, 15, 9, 9] n ++ [15, 5]) ++ [], some 0⟩
      rw [List.append_nil]
  · refine ⟨repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11], ⟨0, 0, 0, -1, true⟩, b_e_path n, ?_, rfl, ?_⟩
    · exact (by decide : Terminal ⟨0, 0, 0, -1, true⟩ (some 0))
    · change (⟨repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11], some 0⟩ : Word) =
        ⟨(repeats [11, 11, 11, 11, 0, 0] n ++ [11, 11]) ++ [], some 0⟩
      rw [List.append_nil]

private theorem repeats_d_digits (n : Nat) :
    ∀ q ∈ repeats [11, 11, 11, 11, 0, 0] n, q = 0 ∨ q = 11 := by
  induction n with
  | zero =>
    intro q hq
    change q ∈ ([] : List Nat) at hq
    cases hq
  | succ n ih =>
    intro q hq
    change q ∈ [11, 11, 11, 11, 0, 0] ++
      repeats [11, 11, 11, 11, 0, 0] n at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact (by decide : ∀ q ∈ [11, 11, 11, 11, 0, 0],
        q = 0 ∨ q = 11) q hq
    · exact ih q hq

private theorem repeats_tail_d_digits (tail : List Nat)
    (ht : ∀ q ∈ tail, q = 0 ∨ q = 11) (n : Nat) :
    ∀ q ∈ repeats [11, 11, 11, 11, 0, 0] n ++ tail,
      q = 0 ∨ q = 11 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact repeats_d_digits n q hq
  · exact ht q hq

private theorem fullD_of_parts {w : Word}
    (hp : ∀ q ∈ w.pairs, q = 0 ∨ q = 11)
    (hc : ∀ q ∈ w.center.toList, q = 0 ∨ q = 11) : FullD w := by
  intro q hq
  change q ∈ w.pairs ++ (w.center.toList ++ w.pairs.reverse) at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hp q hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact hc q hq
    · exact hp q (List.mem_reverse.mp hq)

private theorem a_fullD (n : Nat) : FullD (phaseA n).d := by
  apply fullD_of_parts
  · exact repeats_tail_d_digits [11, 11, 11, 11, 0, 0] (by decide) n
  · exact (by decide : ∀ q ∈ ([] : List Nat), q = 0 ∨ q = 11)

private theorem b_fullD (n : Nat) : FullD (phaseB n).d := by
  apply fullD_of_parts
  · exact repeats_tail_d_digits [11, 11] (by decide) n
  · exact (by decide : ∀ q ∈ [0], q = 0 ∨ q = 11)

/-- Phase A: the input tail has five pairs; the genuine extra G pair makes the other tails six. -/
theorem phaseA_completion (n : Nat) :
    Completion ⟨0, 0, 1, -1, true⟩ (some 7) (phaseA n) ∧
    (phaseA n).u.pairs.length = 6 * n + 5 ∧
    (phaseA n).g.pairs.length = 6 * n + 6 ∧
    (phaseA n).f.pairs.length = 6 * n + 6 ∧
    (phaseA n).e.pairs.length = 6 * n + 6 ∧
    (phaseA n).d.pairs.length = 6 * n + 6 ∧
    FullD (phaseA n).d := by
  refine ⟨a_maps n, ?_, ?_, ?_, ?_, ?_, a_fullD n⟩ <;>
    simp [phaseA, repeats_length]

/-- Phase B: all tails have two pairs; true centers are none, 14, 10, 0, 0. -/
theorem phaseB_completion (n : Nat) :
    Completion ⟨0, 1, 0, -1, true⟩ none (phaseB n) ∧
    (phaseB n).u.pairs.length = 6 * n + 2 ∧
    (phaseB n).g.pairs.length = 6 * n + 2 ∧
    (phaseB n).f.pairs.length = 6 * n + 2 ∧
    (phaseB n).e.pairs.length = 6 * n + 2 ∧
    (phaseB n).d.pairs.length = 6 * n + 2 ∧
    FullD (phaseB n).d := by
  refine ⟨b_maps n, ?_, ?_, ?_, ?_, ?_, b_fullD n⟩ <;>
    simp [phaseB, repeats_length]

/-- No uniform suffix-length bound follows from these four relative maps and full-D alone. -/
theorem arbitrarily_long_relative_completions (bound : Nat) :
    ∃ a b : Rows,
      Completion ⟨0, 0, 1, -1, true⟩ (some 7) a ∧
      Completion ⟨0, 1, 0, -1, true⟩ none b ∧
      bound < a.u.pairs.length ∧ bound < b.u.pairs.length ∧
      FullD a.d ∧ FullD b.d := by
  obtain ⟨ha, hla, _, _, _, _, hda⟩ := phaseA_completion bound
  obtain ⟨hb, hlb, _, _, _, _, hdb⟩ := phaseB_completion bound
  refine ⟨phaseA bound, phaseB bound, ha, hb, ?_, ?_, hda, hdb⟩
  · rw [hla]
    omega
  · rw [hlb]
    omega

#print axioms phaseA_completion
#print axioms phaseB_completion
#print axioms arbitrarily_long_relative_completions

end P196.OriginalForwardImage.PostNeutralRelativeCompletions
