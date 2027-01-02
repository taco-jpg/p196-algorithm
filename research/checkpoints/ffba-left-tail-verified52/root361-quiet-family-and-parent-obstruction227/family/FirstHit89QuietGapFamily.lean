import P196.OriginalCountObserver.HistoryTenBadSafeAncestry

/-! A compatible unbounded-width central-zero motif.
All ten original transitions share the SAME padding parameter.
The finite prefix paths end at literal zero-carry self loops, so the
original transducer theorem proves every padded edge at every width.
This module makes no fullRawSignature singleton or literal196 claim. -/
namespace P196.OriginalCountObserver.FirstHit89QuietGapFamily

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard
  (V pairMod33 foldedResidue33 value_mod33_equals_foldedResidue33 residue33_iff_dvd11_not_mod3)
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def quiet (b : Nat) : State :=
  ⟨b, 0, 0, if b = 0 then -1 else 0, true⟩

private theorem quiet_edge (b : Nat) :
    Transition (quiet b) 0 (quiet b) := by
  simp [Transition, quiet, nextState]

private theorem quiet_emit (b : Nat) : emit (quiet b) 0 0 = 0 := by
  by_cases hb : b = 0 <;> simp [emit, quiet, hb]

private theorem quiet_path (b k : Nat) :
    PairPath (quiet b) (List.replicate k 0) (List.replicate k 0) (quiet b) := by
  induction k with
  | zero => exact PairPath.nil _
  | succ k ih =>
    have hstep := PairPath.cons (quiet_edge b) ih
    change PairPath (quiet b) (0 :: List.replicate k 0)
      (emit (quiet b) 0 0 :: List.replicate k 0) (quiet b) at hstep
    simpa only [List.replicate_succ, quiet_emit] using hstep

private theorem path_append {s t u : State} {xs ys zs ws : List Nat}
    (h : PairPath s xs ys t) (h' : PairPath t zs ws u) :
    PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction h with
  | nil _ => exact h'
  | cons he ht ih => exact PairPath.cons he (ih h')

private theorem zeros_commute (k : Nat) :
    List.replicate k 0 ++ [0] = [0] ++ List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [List.replicate_succ, List.cons_append] using congrArg (List.cons 0) ih

private theorem padded_path_semantics (b : Nat) (hb : b ≤ 1)
    (xs ys : List Nat) (c : Option Nat) (k : Nat)
    (hp : PairPath (initial b) xs ys (quiet b))
    (ht : Terminal (quiet b) c)
    (hz : terminalExtra (quiet b) c = none ∨ terminalExtra (quiet b) c = some 0) :
    Ready (⟨xs ++ List.replicate k 0, c⟩ : Word) ∧
      stepWord (⟨xs ++ List.replicate k 0, c⟩ : Word) =
        ⟨(ys ++ (terminalExtra (quiet b) c).toList) ++ List.replicate k 0,
          terminalCenter (quiet b) c⟩ := by
  have h := pairPath_semantics b hb
    (xs ++ List.replicate k 0) (ys ++ List.replicate k 0)
    (quiet b) c (path_append hp (quiet_path b k)) ht
  refine ⟨h.1, ?_⟩
  rw [h.2]
  apply congrArg (fun ps : List Nat => (⟨ps, terminalCenter (quiet b) c⟩ : Word))
  rcases hz with hz | hz
  · simp only [hz, Option.toList_none, List.append_nil]
  · simp only [hz, Option.toList_some, List.append_assoc, zeros_commute]

private def row_00 (k : Nat) : Word :=
  ⟨[6, 5, 13, 11, 16, 11, 13, 5, 6, 0, 0] ++ List.replicate k 0, some 0⟩

private def row_01 (k : Nat) : Word :=
  ⟨[12, 11, 7, 4, 14, 4, 7, 11, 12, 0, 0] ++ List.replicate k 0, some 0⟩

private def row_02 (k : Nat) : Word :=
  ⟨[3, 5, 9, 11, 9, 9, 11, 9, 5, 3, 0, 0] ++ List.replicate k 0, none⟩

private def row_03 (k : Nat) : Word :=
  ⟨[6, 11, 9, 3, 0, 0, 3, 9, 11, 6, 0, 0] ++ List.replicate k 0, none⟩

private def row_04 (k : Nat) : Word :=
  ⟨[13, 2, 9, 7, 0, 0, 7, 9, 2, 13, 0, 0] ++ List.replicate k 0, none⟩

private def row_05 (k : Nat) : Word :=
  ⟨[4, 6, 11, 16, 7, 0, 7, 16, 11, 6, 4, 0] ++ List.replicate k 0, some 0⟩

private def row_06 (k : Nat) : Word :=
  ⟨[8, 13, 3, 13, 15, 0, 15, 13, 3, 13, 8, 0] ++ List.replicate k 0, some 0⟩

private def row_07 (k : Nat) : Word :=
  ⟨[17, 6, 8, 7, 11, 2, 11, 7, 8, 6, 17, 0] ++ List.replicate k 0, some 0⟩

private def row_08 (k : Nat) : Word :=
  ⟨[8, 14, 14, 15, 9, 4, 4, 9, 15, 14, 14, 8, 0] ++ List.replicate k 0, none⟩

private def row_09 (k : Nat) : Word :=
  ⟨[17, 9, 10, 11, 9, 9, 9, 9, 11, 10, 9, 17, 0] ++ List.replicate k 0, none⟩

private def row_10 (k : Nat) : Word :=
  ⟨[8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] ++ List.replicate k 0, some 0⟩

def family (k : Nat) : Word := row_10 k

private theorem prefix_path_0 :
    PairPath (initial 0) [6, 5, 13, 11, 16, 11, 13, 5, 6, 0, 0] [12, 11, 7, 4, 14, 4, 7, 11, 12, 0, 0] (quiet 0) := by
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := quiet 0) (by decide)
  exact PairPath.nil _

private theorem edge_0 (k : Nat) :
    Ready (row_00 k) ∧ stepWord (row_00 k) = row_01 k := by
  exact padded_path_semantics 0 (by decide) [6, 5, 13, 11, 16, 11, 13, 5, 6, 0, 0]
    [12, 11, 7, 4, 14, 4, 7, 11, 12, 0, 0] (some 0) k prefix_path_0 (by decide) (by decide)

private theorem prefix_path_1 :
    PairPath (initial 1) [12, 11, 7, 4, 14, 4, 7, 11, 12, 0, 0] [3, 5, 9, 11, 9, 9, 11, 9, 5, 3, 0] (quiet 1) := by
  apply PairPath.cons (t := ⟨1, 1, 1, 3, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 5, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 4, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 4, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 8, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := quiet 1) (by decide)
  exact PairPath.nil _

private theorem edge_1 (k : Nat) :
    Ready (row_01 k) ∧ stepWord (row_01 k) = row_02 k := by
  exact padded_path_semantics 1 (by decide) [12, 11, 7, 4, 14, 4, 7, 11, 12, 0, 0]
    [3, 5, 9, 11, 9, 9, 11, 9, 5, 3, 0] (some 0) k prefix_path_1 (by decide) (by decide)

private theorem prefix_path_2 :
    PairPath (initial 0) [3, 5, 9, 11, 9, 9, 11, 9, 5, 3, 0, 0] [6, 11, 9, 3, 0, 0, 3, 9, 11, 6, 0, 0] (quiet 0) := by
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := quiet 0) (by decide)
  exact PairPath.nil _

private theorem edge_2 (k : Nat) :
    Ready (row_02 k) ∧ stepWord (row_02 k) = row_03 k := by
  exact padded_path_semantics 0 (by decide) [3, 5, 9, 11, 9, 9, 11, 9, 5, 3, 0, 0]
    [6, 11, 9, 3, 0, 0, 3, 9, 11, 6, 0, 0] (none) k prefix_path_2 (by decide) (by decide)

private theorem prefix_path_3 :
    PairPath (initial 0) [6, 11, 9, 3, 0, 0, 3, 9, 11, 6, 0, 0] [13, 2, 9, 7, 0, 0, 7, 9, 2, 13, 0, 0] (quiet 0) := by
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := quiet 0) (by decide)
  exact PairPath.nil _

private theorem edge_3 (k : Nat) :
    Ready (row_03 k) ∧ stepWord (row_03 k) = row_04 k := by
  exact padded_path_semantics 0 (by decide) [6, 11, 9, 3, 0, 0, 3, 9, 11, 6, 0, 0]
    [13, 2, 9, 7, 0, 0, 7, 9, 2, 13, 0, 0] (none) k prefix_path_3 (by decide) (by decide)

private theorem prefix_path_4 :
    PairPath (initial 1) [13, 2, 9, 7, 0, 0, 7, 9, 2, 13, 0, 0] [4, 6, 11, 16, 7, 0, 7, 16, 11, 6, 4, 0] (quiet 1) := by
  apply PairPath.cons (t := ⟨1, 1, 0, 3, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 9, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 9, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 3, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 3, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 0, true⟩) (by decide)
  apply PairPath.cons (t := quiet 1) (by decide)
  exact PairPath.nil _

private theorem edge_4 (k : Nat) :
    Ready (row_04 k) ∧ stepWord (row_04 k) = row_05 k := by
  exact padded_path_semantics 1 (by decide) [13, 2, 9, 7, 0, 0, 7, 9, 2, 13, 0, 0]
    [4, 6, 11, 16, 7, 0, 7, 16, 11, 6, 4, 0] (none) k prefix_path_4 (by decide) (by decide)

private theorem prefix_path_5 :
    PairPath (initial 0) [4, 6, 11, 16, 7, 0, 7, 16, 11, 6, 4, 0] [8, 13, 3, 13, 15, 0, 15, 13, 3, 13, 8, 0] (quiet 0) := by
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := quiet 0) (by decide)
  exact PairPath.nil _

private theorem edge_5 (k : Nat) :
    Ready (row_05 k) ∧ stepWord (row_05 k) = row_06 k := by
  exact padded_path_semantics 0 (by decide) [4, 6, 11, 16, 7, 0, 7, 16, 11, 6, 4, 0]
    [8, 13, 3, 13, 15, 0, 15, 13, 3, 13, 8, 0] (some 0) k prefix_path_5 (by decide) (by decide)

private theorem prefix_path_6 :
    PairPath (initial 0) [8, 13, 3, 13, 15, 0, 15, 13, 3, 13, 8, 0] [17, 6, 8, 7, 11, 2, 11, 7, 8, 6, 17, 0] (quiet 0) := by
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := quiet 0) (by decide)
  exact PairPath.nil _

private theorem edge_6 (k : Nat) :
    Ready (row_06 k) ∧ stepWord (row_06 k) = row_07 k := by
  exact padded_path_semantics 0 (by decide) [8, 13, 3, 13, 15, 0, 15, 13, 3, 13, 8, 0]
    [17, 6, 8, 7, 11, 2, 11, 7, 8, 6, 17, 0] (some 0) k prefix_path_6 (by decide) (by decide)

private theorem prefix_path_7 :
    PairPath (initial 1) [17, 6, 8, 7, 11, 2, 11, 7, 8, 6, 17, 0] [8, 14, 14, 15, 9, 4, 4, 9, 15, 14, 14, 8] (quiet 1) := by
  apply PairPath.cons (t := ⟨1, 1, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 6, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 8, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 8, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 3, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 0, 8, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 0, 1, 7, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := quiet 1) (by decide)
  exact PairPath.nil _

private theorem edge_7 (k : Nat) :
    Ready (row_07 k) ∧ stepWord (row_07 k) = row_08 k := by
  exact padded_path_semantics 1 (by decide) [17, 6, 8, 7, 11, 2, 11, 7, 8, 6, 17, 0]
    [8, 14, 14, 15, 9, 4, 4, 9, 15, 14, 14, 8] (some 0) k prefix_path_7 (by decide) (by decide)

private theorem prefix_path_8 :
    PairPath (initial 0) [8, 14, 14, 15, 9, 4, 4, 9, 15, 14, 14, 8, 0] [17, 9, 10, 11, 9, 9, 9, 9, 11, 10, 9, 17, 0] (quiet 0) := by
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 1, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 1, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨0, 0, 0, -1, true⟩) (by decide)
  apply PairPath.cons (t := quiet 0) (by decide)
  exact PairPath.nil _

private theorem edge_8 (k : Nat) :
    Ready (row_08 k) ∧ stepWord (row_08 k) = row_09 k := by
  exact padded_path_semantics 0 (by decide) [8, 14, 14, 15, 9, 4, 4, 9, 15, 14, 14, 8, 0]
    [17, 9, 10, 11, 9, 9, 9, 9, 11, 10, 9, 17, 0] (none) k prefix_path_8 (by decide) (by decide)

private theorem prefix_path_9 :
    PairPath (initial 1) [17, 9, 10, 11, 9, 9, 9, 9, 11, 10, 9, 17, 0] [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] (quiet 1) := by
  apply PairPath.cons (t := ⟨1, 1, 1, 8, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 2, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 1, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 1, 0, true⟩) (by decide)
  apply PairPath.cons (t := ⟨1, 1, 0, 7, true⟩) (by decide)
  apply PairPath.cons (t := quiet 1) (by decide)
  exact PairPath.nil _

private theorem edge_9 (k : Nat) :
    Ready (row_09 k) ∧ stepWord (row_09 k) = row_10 k := by
  exact padded_path_semantics 1 (by decide) [17, 9, 10, 11, 9, 9, 9, 9, 11, 10, 9, 17, 0]
    [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] (none) k prefix_path_9 (by decide) (by decide)

private theorem fold_zeros (k : Nat) :
    (List.replicate k 0).foldl (fun a q => (10 * a + q) % 33) 11 = 11 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ, List.foldl_cons] using ih

private theorem ready_0 (k : Nat) : ModElevenReady (row_00 k) := by
  refine ⟨(edge_0 k).1, ?_⟩
  have hp : pairMod33 (row_00 k).pairs = 11 := by
    simp only [row_00, pairMod33, List.foldl_append]
    change (List.replicate k 0).foldl (fun a q => (10 * a + q) % 33) 11 = 11
    exact fold_zeros k
  have hv : V (row_00 k) % 33 = 22 := by
    rw [value_mod33_equals_foldedResidue33]
    change (if (row_00 k).pairs.length % 2 = 0
      then (20 * pairMod33 (row_00 k).pairs + 0) % 33
      else (2 * pairMod33 (row_00 k).pairs + 10 * 0) % 33) = 22
    rw [hp]
    split <;> decide
  exact Nat.mod_eq_zero_of_dvd
    ((residue33_iff_dvd11_not_mod3 (V (row_00 k))).mp (Or.inr hv)).1

private theorem ready_1 (k : Nat) : ModElevenReady (row_01 k) := by
  have h := mod_eleven_ready_step (row_00 k) (ready_0 k)
  rw [(edge_0 k).2] at h
  exact h

private theorem ready_2 (k : Nat) : ModElevenReady (row_02 k) := by
  have h := mod_eleven_ready_step (row_01 k) (ready_1 k)
  rw [(edge_1 k).2] at h
  exact h

private theorem ready_3 (k : Nat) : ModElevenReady (row_03 k) := by
  have h := mod_eleven_ready_step (row_02 k) (ready_2 k)
  rw [(edge_2 k).2] at h
  exact h

private theorem ready_4 (k : Nat) : ModElevenReady (row_04 k) := by
  have h := mod_eleven_ready_step (row_03 k) (ready_3 k)
  rw [(edge_3 k).2] at h
  exact h

private theorem ready_5 (k : Nat) : ModElevenReady (row_05 k) := by
  have h := mod_eleven_ready_step (row_04 k) (ready_4 k)
  rw [(edge_4 k).2] at h
  exact h

private theorem ready_6 (k : Nat) : ModElevenReady (row_06 k) := by
  have h := mod_eleven_ready_step (row_05 k) (ready_5 k)
  rw [(edge_5 k).2] at h
  exact h

private theorem ready_7 (k : Nat) : ModElevenReady (row_07 k) := by
  have h := mod_eleven_ready_step (row_06 k) (ready_6 k)
  rw [(edge_6 k).2] at h
  exact h

private theorem ready_8 (k : Nat) : ModElevenReady (row_08 k) := by
  have h := mod_eleven_ready_step (row_07 k) (ready_7 k)
  rw [(edge_7 k).2] at h
  exact h

private theorem ready_9 (k : Nat) : ModElevenReady (row_09 k) := by
  have h := mod_eleven_ready_step (row_08 k) (ready_8 k)
  rw [(edge_8 k).2] at h
  exact h

private theorem ready_10 (k : Nat) : ModElevenReady (row_10 k) := by
  have h := mod_eleven_ready_step (row_09 k) (ready_9 k)
  rw [(edge_9 k).2] at h
  exact h

private theorem safe_5 (k : Nat) :
    ¬ BadWord (width (row_05 k)) (columns (row_05 k)) := by
  rintro (hlow | hspecial)
  · have hi : 2 < width (row_05 k) := by
      simp [width, fullCoefficients, row_05] <;> omega
    have hn := hlow 2 hi
    have he : columns (row_05 k) 2 = 11 := rfl
    omega
  · have he : columns (row_05 k) 0 = 4 := rfl
    have hh := hspecial.1
    omega

private theorem safe_6 (k : Nat) :
    ¬ BadWord (width (row_06 k)) (columns (row_06 k)) := by
  rintro (hlow | hspecial)
  · have hi : 1 < width (row_06 k) := by
      simp [width, fullCoefficients, row_06] <;> omega
    have hn := hlow 1 hi
    have he : columns (row_06 k) 1 = 13 := rfl
    omega
  · have he : columns (row_06 k) 0 = 8 := rfl
    have hh := hspecial.1
    omega

private theorem safe_7 (k : Nat) :
    ¬ BadWord (width (row_07 k)) (columns (row_07 k)) := by
  rintro (hlow | hspecial)
  · have hi : 0 < width (row_07 k) := by
      simp [width, fullCoefficients, row_07] <;> omega
    have hn := hlow 0 hi
    have he : columns (row_07 k) 0 = 17 := rfl
    omega
  · have he : columns (row_07 k) 0 = 17 := rfl
    have hh := hspecial.1
    omega

private theorem safe_8 (k : Nat) :
    ¬ BadWord (width (row_08 k)) (columns (row_08 k)) := by
  rintro (hlow | hspecial)
  · have hi : 1 < width (row_08 k) := by
      simp [width, fullCoefficients, row_08] <;> omega
    have hn := hlow 1 hi
    have he : columns (row_08 k) 1 = 14 := rfl
    omega
  · have he : columns (row_08 k) 0 = 8 := rfl
    have hh := hspecial.1
    omega

private theorem safe_9 (k : Nat) :
    ¬ BadWord (width (row_09 k)) (columns (row_09 k)) := by
  rintro (hlow | hspecial)
  · have hi : 0 < width (row_09 k) := by
      simp [width, fullCoefficients, row_09] <;> omega
    have hn := hlow 0 hi
    have he : columns (row_09 k) 0 = 17 := rfl
    omega
  · have he : columns (row_09 k) 0 = 17 := rfl
    have hh := hspecial.1
    omega

theorem family_history_ten (k : Nat) : ModElevenHistory 10 (family k) := by
  exact ⟨row_09 k, ready_9 k, (edge_9 k).2,
    row_08 k, ready_8 k, (edge_8 k).2,
    row_07 k, ready_7 k, (edge_7 k).2,
    row_06 k, ready_6 k, (edge_6 k).2,
    row_05 k, ready_5 k, (edge_5 k).2,
    row_04 k, ready_4 k, (edge_4 k).2,
    row_03 k, ready_3 k, (edge_3 k).2,
    row_02 k, ready_2 k, (edge_2 k).2,
    row_01 k, ready_1 k, (edge_1 k).2,
    row_00 k, ready_0 k, (edge_0 k).2, ready_0 k⟩

theorem family_safe_five (k : Nat) : SafePredecessors 5 (family k) := by
  exact ⟨row_09 k, ready_9 k, safe_9 k, (edge_9 k).2,
    row_08 k, ready_8 k, safe_8 k, (edge_8 k).2,
    row_07 k, ready_7 k, safe_7 k, (edge_7 k).2,
    row_06 k, ready_6 k, safe_6 k, (edge_6 k).2,
    row_05 k, ready_5 k, safe_5 k, (edge_5 k).2, True.intro⟩

private theorem getD_small (xs : List Nat) (i : Nat)
    (h : ∀ a, a ∈ xs → a ≤ 9) : xs.getD i 0 ≤ 9 := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => exact h a List.mem_cons_self
    | succ i =>
      exact ih i (fun b hb => h b (List.mem_cons_of_mem a hb))

theorem family_bad (k : Nat) :
    BadWord (width (family k)) (columns (family k)) := by
  have hp : ∀ a, a ∈ (family k).pairs → a ≤ 9 := by
    intro a ha
    change a ∈ [8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] ++ List.replicate k 0 at ha
    rcases List.mem_append.mp ha with ha | ha
    · have hc : ([8, 8, 1, 3, 2, 0, 0, 0, 2, 3, 1, 8, 8] : List Nat).all
          (fun a => decide (a ≤ 9)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hc a ha)
    · have he : a = 0 := (List.mem_replicate.mp ha).2
      omega
  apply finiteBad_sound
  apply Or.inl
  intro i
  apply getD_small
  intro a ha
  simp only [fullCoefficients, List.mem_append, List.mem_reverse] at ha
  rcases ha with (ha | ha) | ha
  · exact hp a ha
  · have he : a = 0 := by
      simpa only [family, row_10, Option.toList_some, List.mem_singleton] using ha
    omega
  · exact hp a ha

theorem family_width (k : Nat) : width (family k) = 27 + 2 * k := by
  simp [width, fullCoefficients, family, row_10] <;> omega

theorem arbitrarily_wide_history_safe_bad (B : Nat) :
    ∃ w : Word, B ≤ width w ∧ ModElevenHistory 10 w ∧
      SafePredecessors 5 w ∧ BadWord (width w) (columns w) := by
  refine ⟨family B, ?_, family_history_ten B, family_safe_five B, family_bad B⟩
  rw [family_width]
  omega

#print axioms family_history_ten
#print axioms family_safe_five
#print axioms family_bad
#print axioms family_width
#print axioms arbitrarily_wide_history_safe_bad

end P196.OriginalCountObserver.FirstHit89QuietGapFamily
