import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen

/-!
SOURCE_ONLY_UNCOMPILED. New zero-based U11/Q10 continuation under U9=16.
The imported Eight16 module is an explicit pending dependency.
Original17 binders/14 premises and five conclusion implications are preserved.
All incoming and future equations use one actual A/P/U/T/R/Q history.
Closed Boolean Lean certificates below establish the finite claims independently
of the single exploratory calculation. No actual occurrence is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- Necessary projection of the SAME two growing ancestors. -/
def SixteenIncomingEleventhSupport (w z : Nat) : Prop :=
  (w = 9 ∧ z ≤ 11) ∨
  (w = 11 ∧ 2 ≤ z ∧ z ≤ 13) ∨
  (w = 12 ∧ 5 ≤ z ∧ z ≤ 14) ∨
  (w = 13 ∧ 6 ≤ z ∧ z ≤ 15) ∨
  (w = 14 ∧ 7 ≤ z ∧ z ≤ 16) ∨
  (w = 15 ∧ 8 ≤ z ∧ z ≤ 17) ∨
  (w = 16 ∧ 9 ≤ z ∧ z ≤ 18) ∨
  (w = 17 ∧ 15 ≤ z ∧ z ≤ 18) ∨
  (w = 18 ∧ (z ≤ 7 ∨ z = 9))

instance (w z : Nat) : Decidable (SixteenIncomingEleventhSupport w z) := by
  unfold SixteenIncomingEleventhSupport
  infer_instance

private def support_9_10 (z s : Nat) : Prop :=
  (z = 1 ∧ s = 9) ∨
  (z = 2 ∧ s = 9) ∨
  (z = 3 ∧ s = 9) ∨
  (z = 4 ∧ s = 9) ∨
  (z = 9 ∧ s = 9)

private instance (z s : Nat) : Decidable (support_9_10 z s) := by
  unfold support_9_10
  infer_instance

private def support_9_11 (z s : Nat) : Prop :=
  (z = 4 ∧ s = 0) ∨
  (z = 5 ∧ s = 0) ∨
  (z = 6 ∧ s = 0) ∨
  (z = 9 ∧ s = 0)

private instance (z s : Nat) : Decidable (support_9_11 z s) := by
  unfold support_9_11
  infer_instance

private def support_11_14 (z s : Nat) : Prop :=
  (z = 11 ∧ s = 9) ∨
  (z = 12 ∧ s = 9) ∨
  (z = 13 ∧ s = 9)

private instance (z s : Nat) : Decidable (support_11_14 z s) := by
  unfold support_11_14
  infer_instance

private def support_12_14 (z s : Nat) : Prop :=
  (z = 5 ∧ s = 4) ∨
  (z = 6 ∧ s = 4) ∨
  (z = 6 ∧ s = 5) ∨
  (z = 7 ∧ s = 5) ∨
  (z = 8 ∧ s = 5) ∨
  (z = 9 ∧ s = 4) ∨
  (z = 9 ∧ s = 5) ∨
  (z = 9 ∧ s = 6) ∨
  (z = 10 ∧ s = 6) ∨
  (z = 11 ∧ s = 6) ∨
  (z = 12 ∧ s = 7) ∨
  (z = 13 ∧ s = 7) ∨
  (z = 14 ∧ s = 9)

private instance (z s : Nat) : Decidable (support_12_14 z s) := by
  unfold support_12_14
  infer_instance

private def support_13_14 (z s : Nat) : Prop :=
  (z = 6 ∧ s = 13) ∨
  (z = 7 ∧ s = 13) ∨
  (z = 8 ∧ s = 13) ∨
  (z = 9 ∧ s = 13) ∨
  (z = 9 ∧ s = 14) ∨
  (z = 10 ∧ s = 14) ∨
  (z = 11 ∧ s = 14) ∨
  (z = 11 ∧ s = 15) ∨
  (z = 12 ∧ s = 15) ∨
  (z = 13 ∧ s = 15) ∨
  (z = 14 ∧ s = 15) ∨
  (z = 14 ∧ s = 16) ∨
  (z = 15 ∧ s = 16)

private instance (z s : Nat) : Decidable (support_13_14 z s) := by
  unfold support_13_14
  infer_instance

private def support_14_14 (z s : Nat) : Prop :=
  (z = 9 ∧ s = 9)

private instance (z s : Nat) : Decidable (support_14_14 z s) := by
  unfold support_14_14
  infer_instance

private def support_14_15 (z s : Nat) : Prop :=
  (z = 7 ∧ s = 1) ∨
  (z = 8 ∧ s = 1) ∨
  (z = 9 ∧ s = 0) ∨
  (z = 11 ∧ s = 3) ∨
  (z = 12 ∧ s = 3) ∨
  (z = 13 ∧ s = 3) ∨
  (z = 14 ∧ s = 3) ∨
  (z = 14 ∧ s = 4) ∨
  (z = 15 ∧ s = 4) ∨
  (z = 16 ∧ s = 4) ∨
  (z = 16 ∧ s = 5)

private instance (z s : Nat) : Decidable (support_14_15 z s) := by
  unfold support_14_15
  infer_instance

private def support_15_15 (z s : Nat) : Prop :=
  (z = 8 ∧ s = 9) ∨
  (z = 9 ∧ s = 8) ∨
  (z = 9 ∧ s = 10) ∨
  (z = 10 ∧ s = 10) ∨
  (z = 11 ∧ s = 10) ∨
  (z = 14 ∧ s = 12) ∨
  (z = 15 ∧ s = 12) ∨
  (z = 16 ∧ s = 12) ∨
  (z = 16 ∧ s = 13) ∨
  (z = 17 ∧ s = 13)

private instance (z s : Nat) : Decidable (support_15_15 z s) := by
  unfold support_15_15
  infer_instance

private def support_16_15 (z s : Nat) : Prop :=
  (z = 9 ∧ s = 14) ∨
  (z = 9 ∧ s = 15) ∨
  (z = 9 ∧ s = 18) ∨
  (z = 10 ∧ s = 18) ∨
  (z = 11 ∧ s = 18)

private instance (z s : Nat) : Decidable (support_16_15 z s) := by
  unfold support_16_15
  infer_instance

private def support_16_16 (z s : Nat) : Prop :=
  (z = 11 ∧ s = 9) ∨
  (z = 12 ∧ s = 9) ∨
  (z = 13 ∧ s = 9) ∨
  (z = 14 ∧ s = 0) ∨
  (z = 14 ∧ s = 9) ∨
  (z = 15 ∧ s = 0) ∨
  (z = 16 ∧ s = 0)

private instance (z s : Nat) : Decidable (support_16_16 z s) := by
  unfold support_16_16
  infer_instance

private def support_17_16 (z s : Nat) : Prop :=
  (z = 15 ∧ s = 8) ∨
  (z = 16 ∧ s = 8) ∨
  (z = 16 ∧ s = 9) ∨
  (z = 17 ∧ s = 9) ∨
  (z = 18 ∧ s = 9)

private instance (z s : Nat) : Decidable (support_17_16 z s) := by
  unfold support_17_16
  infer_instance

private def support_18_16 (z s : Nat) : Prop :=
  (z = 1 ∧ s = 11) ∨
  (z = 2 ∧ s = 11) ∨
  (z = 3 ∧ s = 11) ∨
  (z = 4 ∧ s = 12) ∨
  (z = 5 ∧ s = 12) ∨
  (z = 6 ∧ s = 12) ∨
  (z = 6 ∧ s = 13) ∨
  (z = 7 ∧ s = 13) ∨
  (z = 9 ∧ s = 12) ∨
  (z = 9 ∧ s = 14)

private instance (z s : Nat) : Decidable (support_18_16 z s) := by
  unfold support_18_16
  infer_instance

/-- Exact87 necessary (U10,Q9,U11,Q10) alternatives. -/
def SixteenEleventhSupport (w q z s : Nat) : Prop :=
  (w = 9 ∧ q = 10 ∧ support_9_10 z s) ∨
  (w = 9 ∧ q = 11 ∧ support_9_11 z s) ∨
  (w = 11 ∧ q = 14 ∧ support_11_14 z s) ∨
  (w = 12 ∧ q = 14 ∧ support_12_14 z s) ∨
  (w = 13 ∧ q = 14 ∧ support_13_14 z s) ∨
  (w = 14 ∧ q = 14 ∧ support_14_14 z s) ∨
  (w = 14 ∧ q = 15 ∧ support_14_15 z s) ∨
  (w = 15 ∧ q = 15 ∧ support_15_15 z s) ∨
  (w = 16 ∧ q = 15 ∧ support_16_15 z s) ∨
  (w = 16 ∧ q = 16 ∧ support_16_16 z s) ∨
  (w = 17 ∧ q = 16 ∧ support_17_16 z s) ∨
  (w = 18 ∧ q = 16 ∧ support_18_16 z s)

instance (w q z s : Nat) : Decidable (SixteenEleventhSupport w q z s) := by
  unfold SixteenEleventhSupport
  infer_instance

/-- Selected forced cuts in the same U/T/R/Q history. -/
def SixteenEleventhCarrySupport
    (w q z s u v r a b c q11 qh11 qh10 : Nat) : Prop :=
  ((w = 9 ∧ q = 10) → u = 0 ∧ v = 0 ∧ r = 1) ∧
  ((w = 9 ∧ q = 11) → u = 0 ∧ v = 1 ∧ r = 0) ∧
  ((w = 11 ∧ q = 14) → u = 1 ∧ v = 0 ∧ r = 1) ∧
  ((w = 14 ∧ q = 14) →
    z = 9 ∧ s = 9 ∧ u = 0 ∧ v = 0 ∧ r = 1 ∧
    a = 0 ∧ b = 0 ∧ c = 1 ∧ q11 = 9 ∧ qh10 = qh11) ∧
  ((w = 18 ∧ s = 14) →
    z = 9 ∧ u = 1 ∧ v = 0 ∧ r = 0 ∧
    a = 1 ∧ b = 0 ∧ c = 1 ∧ q11 = 4 ∧ qh11 = 0)

instance (w q z s u v r a b c q11 qh11 qh10 : Nat) :
    Decidable (SixteenEleventhCarrySupport w q z s u v r a b c q11 qh11 qh10) := by
  unfold SixteenEleventhCarrySupport
  infer_instance

private def incomingP10 (a9 x y a : Nat) : Nat :=
  (x + a9 / 10) % 10 + (a9 + (x + (y + a) / 10) / 10) % 10

private def incomingP11 (a9 x y a : Nat) : Nat :=
  (y + (x + a9 / 10) / 10) % 10 + (x + (y + a) / 10) % 10

private def incomingW (a9 x y a b : Nat) : Nat :=
  incomingP10 a9 x y a % 10 + 8 +
    (incomingP10 a9 x y a + (incomingP11 a9 x y a + b) / 10) / 10

private def incomingZ (a9 x y a b : Nat) : Nat :=
  (incomingP11 a9 x y a + incomingP10 a9 x y a / 10) % 10 +
    (incomingP10 a9 x y a + (incomingP11 a9 x y a + b) / 10) % 10

private def incomingCheck (a9 x y a b : Nat) : Bool :=
  decide (incomingW a9 x y a b = 10 ∨
    SixteenIncomingEleventhSupport (incomingW a9 x y a b) (incomingZ a9 x y a b))

private theorem all_range_at {n : Nat} {f : Nat → Bool}
    (h : (List.range n).all f = true) (i : Nat) (hi : i < n) : f i = true :=
  (List.all_eq_true.mp h) i (List.mem_range.mpr hi)

private theorem extract_incoming (a9 x y a b : Nat)
    (h : (List.range 19).all (fun y =>
      (List.range 2).all (fun a =>
        (List.range 2).all (fun b => incomingCheck a9 x y a b))) = true)
    (hy : y < 19) (ha : a ≤ 1) (hb : b ≤ 1) :
    incomingCheck a9 x y a b = true := by
  have ha' : a < 2 := Nat.lt_succ_of_le ha
  have hb' : b < 2 := Nat.lt_succ_of_le hb
  exact all_range_at (all_range_at (all_range_at h y hy) a ha') b hb'

private theorem incoming_row_2_0 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 0 y a b))) = true := by
  decide

private theorem incoming_row_2_1 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 1 y a b))) = true := by
  decide

private theorem incoming_row_2_2 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 2 y a b))) = true := by
  decide

private theorem incoming_row_2_3 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 3 y a b))) = true := by
  decide

private theorem incoming_row_2_4 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 4 y a b))) = true := by
  decide

private theorem incoming_row_2_5 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 5 y a b))) = true := by
  decide

private theorem incoming_row_2_6 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 6 y a b))) = true := by
  decide

private theorem incoming_row_2_7 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 7 y a b))) = true := by
  decide

private theorem incoming_row_2_8 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 8 y a b))) = true := by
  decide

private theorem incoming_row_2_9 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 9 y a b))) = true := by
  decide

private theorem incoming_row_2_10 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 10 y a b))) = true := by
  decide

private theorem incoming_row_2_11 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 11 y a b))) = true := by
  decide

private theorem incoming_row_2_12 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 12 y a b))) = true := by
  decide

private theorem incoming_row_2_13 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 13 y a b))) = true := by
  decide

private theorem incoming_row_2_14 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 14 y a b))) = true := by
  decide

private theorem incoming_row_2_15 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 15 y a b))) = true := by
  decide

private theorem incoming_row_2_16 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 16 y a b))) = true := by
  decide

private theorem incoming_row_2_17 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 17 y a b))) = true := by
  decide

private theorem incoming_row_2_18 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 2 18 y a b))) = true := by
  decide

private theorem incoming_row_11_0 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 0 y a b))) = true := by
  decide

private theorem incoming_row_11_1 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 1 y a b))) = true := by
  decide

private theorem incoming_row_11_2 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 2 y a b))) = true := by
  decide

private theorem incoming_row_11_3 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 3 y a b))) = true := by
  decide

private theorem incoming_row_11_4 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 4 y a b))) = true := by
  decide

private theorem incoming_row_11_5 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 5 y a b))) = true := by
  decide

private theorem incoming_row_11_6 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 6 y a b))) = true := by
  decide

private theorem incoming_row_11_7 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 7 y a b))) = true := by
  decide

private theorem incoming_row_11_8 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 8 y a b))) = true := by
  decide

private theorem incoming_row_11_9 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 9 y a b))) = true := by
  decide

private theorem incoming_row_11_10 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 10 y a b))) = true := by
  decide

private theorem incoming_row_11_11 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 11 y a b))) = true := by
  decide

private theorem incoming_row_11_12 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 12 y a b))) = true := by
  decide

private theorem incoming_row_11_13 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 13 y a b))) = true := by
  decide

private theorem incoming_row_11_14 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 14 y a b))) = true := by
  decide

private theorem incoming_row_11_15 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 15 y a b))) = true := by
  decide

private theorem incoming_row_11_16 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 16 y a b))) = true := by
  decide

private theorem incoming_row_11_17 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 17 y a b))) = true := by
  decide

private theorem incoming_row_11_18 :
    (List.range 19).all (fun y => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => incomingCheck 11 18 y a b))) = true := by
  decide

private theorem incoming_certificate (a9 x y a b : Nat)
    (ha9 : a9 = 2 ∨ a9 = 11) (hx : x < 19) (hy : y < 19)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    incomingW a9 x y a b = 10 ∨
      SixteenIncomingEleventhSupport (incomingW a9 x y a b) (incomingZ a9 x y a b) := by
  have hxCases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 := by omega
  rcases ha9 with rfl | rfl
  · rcases hxCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact of_decide_eq_true (extract_incoming 2 0 y a b incoming_row_2_0 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 1 y a b incoming_row_2_1 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 2 y a b incoming_row_2_2 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 3 y a b incoming_row_2_3 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 4 y a b incoming_row_2_4 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 5 y a b incoming_row_2_5 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 6 y a b incoming_row_2_6 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 7 y a b incoming_row_2_7 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 8 y a b incoming_row_2_8 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 9 y a b incoming_row_2_9 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 10 y a b incoming_row_2_10 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 11 y a b incoming_row_2_11 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 12 y a b incoming_row_2_12 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 13 y a b incoming_row_2_13 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 14 y a b incoming_row_2_14 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 15 y a b incoming_row_2_15 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 16 y a b incoming_row_2_16 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 17 y a b incoming_row_2_17 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 2 18 y a b incoming_row_2_18 hy ha hb)
  · rcases hxCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact of_decide_eq_true (extract_incoming 11 0 y a b incoming_row_11_0 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 1 y a b incoming_row_11_1 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 2 y a b incoming_row_11_2 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 3 y a b incoming_row_11_3 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 4 y a b incoming_row_11_4 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 5 y a b incoming_row_11_5 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 6 y a b incoming_row_11_6 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 7 y a b incoming_row_11_7 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 8 y a b incoming_row_11_8 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 9 y a b incoming_row_11_9 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 10 y a b incoming_row_11_10 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 11 y a b incoming_row_11_11 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 12 y a b incoming_row_11_12 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 13 y a b incoming_row_11_13 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 14 y a b incoming_row_11_14 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 15 y a b incoming_row_11_15 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 16 y a b incoming_row_11_16 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 17 y a b incoming_row_11_17 hy ha hb)
    · exact of_decide_eq_true (extract_incoming 11 18 y a b incoming_row_11_18 hy ha hb)

private structure TailPorts where
  t10 : Nat
  r10 : Nat
  q10 : Nat
  calcQ9 : Nat
  t11 : Nat
  r11 : Nat
  q11 : Nat
  calcU11 : Nat
  calcT11 : Nat
  calcR11 : Nat
  qh11 : Nat
  qh10 : Nat
  b9 : Nat
  b10 : Nat
  b11 : Nat

private def tailPorts (w q z u v r a b c d : Nat) : TailPorts :=
  let t10 := (w + 1) % 10 + (w + u) % 10
  let r10 := (t10 + 1) % 10 + (t10 + v) % 10
  let q10 := r10 % 10 + (r10 + r) % 10
  let t11 := (z + (w + 1) / 10) % 10 + (z + a) % 10
  let r11 := (t11 + (t10 + 1) / 10) % 10 + (t11 + b) % 10
  let q11 := (r11 + r10 / 10) % 10 + (r11 + c) % 10
  let qh11 := (q11 + d) / 10
  let qh10 := (q10 + qh11) / 10
  { t10 := t10, r10 := r10, q10 := q10
    calcQ9 := 9 + 4 * ((w + u) / 10) +
      2 * ((t10 + v) / 10) + (r10 + r) / 10
    t11 := t11, r11 := r11, q11 := q11
    calcU11 := (z + a) / 10
    calcT11 := (t11 + b) / 10
    calcR11 := (r11 + c) / 10
    qh11 := qh11, qh10 := qh10, b9 := q % 10
    b10 := (q10 + 1) % 10 + (q + qh10) % 10
    b11 := (q11 + (q10 + 1) / 10) % 10 + (q10 + qh11) % 10 }

private def FutureGuard (w q z u v r a b c d : Nat) : Prop :=
  let p := tailPorts w q z u v r a b c d
  p.calcQ9 = q ∧ p.calcU11 = u ∧ p.calcT11 = v ∧ p.calcR11 = r ∧
    SixteenIncomingEleventhSupport w z ∧
    Compatible p.b9 p.b10 ∧ Compatible p.b10 p.b11

private instance (w q z u v r a b c d : Nat) :
    Decidable (FutureGuard w q z u v r a b c d) := by
  unfold FutureGuard
  infer_instance

private def FutureConclusion (w q z u v r a b c d : Nat) : Prop :=
  let p := tailPorts w q z u v r a b c d
  SixteenEleventhSupport w q z p.q10 ∧
    SixteenEleventhCarrySupport w q z p.q10 u v r a b c p.q11 p.qh11 p.qh10

private instance (w q z u v r a b c d : Nat) :
    Decidable (FutureConclusion w q z u v r a b c d) := by
  unfold FutureConclusion
  infer_instance

private def futureCheck (w q z u v r a b c d : Nat) : Bool :=
  decide (FutureGuard w q z u v r a b c d →
    FutureConclusion w q z u v r a b c d)

private def bitCube (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  (List.range 2).all (fun u => (List.range 2).all (fun v =>
    (List.range 2).all (fun r => (List.range 2).all (fun a =>
      (List.range 2).all (fun b => (List.range 2).all (fun c =>
        (List.range 2).all (fun d => f u v r a b c d)))))))

private theorem bitCube_at (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (h : bitCube f = true) (u v r a b c d : Nat)
    (hu : u ≤ 1) (hv : v ≤ 1) (hr : r ≤ 1) (ha : a ≤ 1)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    f u v r a b c d = true := by
  unfold bitCube at h
  exact all_range_at
    (all_range_at
      (all_range_at
        (all_range_at
          (all_range_at
            (all_range_at
              (all_range_at h u (Nat.lt_succ_of_le hu))
              v (Nat.lt_succ_of_le hv))
            r (Nat.lt_succ_of_le hr))
          a (Nat.lt_succ_of_le ha))
        b (Nat.lt_succ_of_le hb))
      c (Nat.lt_succ_of_le hc))
    d (Nat.lt_succ_of_le hd)

private theorem future_row_9_10_0 :
    bitCube (fun u v r a b c d => futureCheck 9 10 0 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_1 :
    bitCube (fun u v r a b c d => futureCheck 9 10 1 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_2 :
    bitCube (fun u v r a b c d => futureCheck 9 10 2 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_3 :
    bitCube (fun u v r a b c d => futureCheck 9 10 3 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_4 :
    bitCube (fun u v r a b c d => futureCheck 9 10 4 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_5 :
    bitCube (fun u v r a b c d => futureCheck 9 10 5 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_6 :
    bitCube (fun u v r a b c d => futureCheck 9 10 6 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_7 :
    bitCube (fun u v r a b c d => futureCheck 9 10 7 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_8 :
    bitCube (fun u v r a b c d => futureCheck 9 10 8 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_9 :
    bitCube (fun u v r a b c d => futureCheck 9 10 9 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_10 :
    bitCube (fun u v r a b c d => futureCheck 9 10 10 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_11 :
    bitCube (fun u v r a b c d => futureCheck 9 10 11 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_12 :
    bitCube (fun u v r a b c d => futureCheck 9 10 12 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_13 :
    bitCube (fun u v r a b c d => futureCheck 9 10 13 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_14 :
    bitCube (fun u v r a b c d => futureCheck 9 10 14 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_15 :
    bitCube (fun u v r a b c d => futureCheck 9 10 15 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_16 :
    bitCube (fun u v r a b c d => futureCheck 9 10 16 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_17 :
    bitCube (fun u v r a b c d => futureCheck 9 10 17 u v r a b c d) = true := by
  decide

private theorem future_row_9_10_18 :
    bitCube (fun u v r a b c d => futureCheck 9 10 18 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_0 :
    bitCube (fun u v r a b c d => futureCheck 9 11 0 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_1 :
    bitCube (fun u v r a b c d => futureCheck 9 11 1 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_2 :
    bitCube (fun u v r a b c d => futureCheck 9 11 2 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_3 :
    bitCube (fun u v r a b c d => futureCheck 9 11 3 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_4 :
    bitCube (fun u v r a b c d => futureCheck 9 11 4 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_5 :
    bitCube (fun u v r a b c d => futureCheck 9 11 5 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_6 :
    bitCube (fun u v r a b c d => futureCheck 9 11 6 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_7 :
    bitCube (fun u v r a b c d => futureCheck 9 11 7 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_8 :
    bitCube (fun u v r a b c d => futureCheck 9 11 8 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_9 :
    bitCube (fun u v r a b c d => futureCheck 9 11 9 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_10 :
    bitCube (fun u v r a b c d => futureCheck 9 11 10 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_11 :
    bitCube (fun u v r a b c d => futureCheck 9 11 11 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_12 :
    bitCube (fun u v r a b c d => futureCheck 9 11 12 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_13 :
    bitCube (fun u v r a b c d => futureCheck 9 11 13 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_14 :
    bitCube (fun u v r a b c d => futureCheck 9 11 14 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_15 :
    bitCube (fun u v r a b c d => futureCheck 9 11 15 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_16 :
    bitCube (fun u v r a b c d => futureCheck 9 11 16 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_17 :
    bitCube (fun u v r a b c d => futureCheck 9 11 17 u v r a b c d) = true := by
  decide

private theorem future_row_9_11_18 :
    bitCube (fun u v r a b c d => futureCheck 9 11 18 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_0 :
    bitCube (fun u v r a b c d => futureCheck 11 14 0 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_1 :
    bitCube (fun u v r a b c d => futureCheck 11 14 1 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_2 :
    bitCube (fun u v r a b c d => futureCheck 11 14 2 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_3 :
    bitCube (fun u v r a b c d => futureCheck 11 14 3 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_4 :
    bitCube (fun u v r a b c d => futureCheck 11 14 4 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_5 :
    bitCube (fun u v r a b c d => futureCheck 11 14 5 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_6 :
    bitCube (fun u v r a b c d => futureCheck 11 14 6 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_7 :
    bitCube (fun u v r a b c d => futureCheck 11 14 7 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_8 :
    bitCube (fun u v r a b c d => futureCheck 11 14 8 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_9 :
    bitCube (fun u v r a b c d => futureCheck 11 14 9 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_10 :
    bitCube (fun u v r a b c d => futureCheck 11 14 10 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_11 :
    bitCube (fun u v r a b c d => futureCheck 11 14 11 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_12 :
    bitCube (fun u v r a b c d => futureCheck 11 14 12 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_13 :
    bitCube (fun u v r a b c d => futureCheck 11 14 13 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_14 :
    bitCube (fun u v r a b c d => futureCheck 11 14 14 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_15 :
    bitCube (fun u v r a b c d => futureCheck 11 14 15 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_16 :
    bitCube (fun u v r a b c d => futureCheck 11 14 16 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_17 :
    bitCube (fun u v r a b c d => futureCheck 11 14 17 u v r a b c d) = true := by
  decide

private theorem future_row_11_14_18 :
    bitCube (fun u v r a b c d => futureCheck 11 14 18 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_0 :
    bitCube (fun u v r a b c d => futureCheck 12 14 0 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_1 :
    bitCube (fun u v r a b c d => futureCheck 12 14 1 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_2 :
    bitCube (fun u v r a b c d => futureCheck 12 14 2 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_3 :
    bitCube (fun u v r a b c d => futureCheck 12 14 3 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_4 :
    bitCube (fun u v r a b c d => futureCheck 12 14 4 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_5 :
    bitCube (fun u v r a b c d => futureCheck 12 14 5 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_6 :
    bitCube (fun u v r a b c d => futureCheck 12 14 6 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_7 :
    bitCube (fun u v r a b c d => futureCheck 12 14 7 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_8 :
    bitCube (fun u v r a b c d => futureCheck 12 14 8 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_9 :
    bitCube (fun u v r a b c d => futureCheck 12 14 9 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_10 :
    bitCube (fun u v r a b c d => futureCheck 12 14 10 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_11 :
    bitCube (fun u v r a b c d => futureCheck 12 14 11 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_12 :
    bitCube (fun u v r a b c d => futureCheck 12 14 12 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_13 :
    bitCube (fun u v r a b c d => futureCheck 12 14 13 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_14 :
    bitCube (fun u v r a b c d => futureCheck 12 14 14 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_15 :
    bitCube (fun u v r a b c d => futureCheck 12 14 15 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_16 :
    bitCube (fun u v r a b c d => futureCheck 12 14 16 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_17 :
    bitCube (fun u v r a b c d => futureCheck 12 14 17 u v r a b c d) = true := by
  decide

private theorem future_row_12_14_18 :
    bitCube (fun u v r a b c d => futureCheck 12 14 18 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_0 :
    bitCube (fun u v r a b c d => futureCheck 13 14 0 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_1 :
    bitCube (fun u v r a b c d => futureCheck 13 14 1 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_2 :
    bitCube (fun u v r a b c d => futureCheck 13 14 2 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_3 :
    bitCube (fun u v r a b c d => futureCheck 13 14 3 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_4 :
    bitCube (fun u v r a b c d => futureCheck 13 14 4 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_5 :
    bitCube (fun u v r a b c d => futureCheck 13 14 5 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_6 :
    bitCube (fun u v r a b c d => futureCheck 13 14 6 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_7 :
    bitCube (fun u v r a b c d => futureCheck 13 14 7 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_8 :
    bitCube (fun u v r a b c d => futureCheck 13 14 8 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_9 :
    bitCube (fun u v r a b c d => futureCheck 13 14 9 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_10 :
    bitCube (fun u v r a b c d => futureCheck 13 14 10 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_11 :
    bitCube (fun u v r a b c d => futureCheck 13 14 11 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_12 :
    bitCube (fun u v r a b c d => futureCheck 13 14 12 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_13 :
    bitCube (fun u v r a b c d => futureCheck 13 14 13 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_14 :
    bitCube (fun u v r a b c d => futureCheck 13 14 14 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_15 :
    bitCube (fun u v r a b c d => futureCheck 13 14 15 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_16 :
    bitCube (fun u v r a b c d => futureCheck 13 14 16 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_17 :
    bitCube (fun u v r a b c d => futureCheck 13 14 17 u v r a b c d) = true := by
  decide

private theorem future_row_13_14_18 :
    bitCube (fun u v r a b c d => futureCheck 13 14 18 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_0 :
    bitCube (fun u v r a b c d => futureCheck 14 14 0 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_1 :
    bitCube (fun u v r a b c d => futureCheck 14 14 1 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_2 :
    bitCube (fun u v r a b c d => futureCheck 14 14 2 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_3 :
    bitCube (fun u v r a b c d => futureCheck 14 14 3 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_4 :
    bitCube (fun u v r a b c d => futureCheck 14 14 4 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_5 :
    bitCube (fun u v r a b c d => futureCheck 14 14 5 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_6 :
    bitCube (fun u v r a b c d => futureCheck 14 14 6 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_7 :
    bitCube (fun u v r a b c d => futureCheck 14 14 7 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_8 :
    bitCube (fun u v r a b c d => futureCheck 14 14 8 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_9 :
    bitCube (fun u v r a b c d => futureCheck 14 14 9 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_10 :
    bitCube (fun u v r a b c d => futureCheck 14 14 10 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_11 :
    bitCube (fun u v r a b c d => futureCheck 14 14 11 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_12 :
    bitCube (fun u v r a b c d => futureCheck 14 14 12 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_13 :
    bitCube (fun u v r a b c d => futureCheck 14 14 13 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_14 :
    bitCube (fun u v r a b c d => futureCheck 14 14 14 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_15 :
    bitCube (fun u v r a b c d => futureCheck 14 14 15 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_16 :
    bitCube (fun u v r a b c d => futureCheck 14 14 16 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_17 :
    bitCube (fun u v r a b c d => futureCheck 14 14 17 u v r a b c d) = true := by
  decide

private theorem future_row_14_14_18 :
    bitCube (fun u v r a b c d => futureCheck 14 14 18 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_0 :
    bitCube (fun u v r a b c d => futureCheck 14 15 0 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_1 :
    bitCube (fun u v r a b c d => futureCheck 14 15 1 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_2 :
    bitCube (fun u v r a b c d => futureCheck 14 15 2 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_3 :
    bitCube (fun u v r a b c d => futureCheck 14 15 3 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_4 :
    bitCube (fun u v r a b c d => futureCheck 14 15 4 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_5 :
    bitCube (fun u v r a b c d => futureCheck 14 15 5 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_6 :
    bitCube (fun u v r a b c d => futureCheck 14 15 6 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_7 :
    bitCube (fun u v r a b c d => futureCheck 14 15 7 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_8 :
    bitCube (fun u v r a b c d => futureCheck 14 15 8 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_9 :
    bitCube (fun u v r a b c d => futureCheck 14 15 9 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_10 :
    bitCube (fun u v r a b c d => futureCheck 14 15 10 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_11 :
    bitCube (fun u v r a b c d => futureCheck 14 15 11 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_12 :
    bitCube (fun u v r a b c d => futureCheck 14 15 12 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_13 :
    bitCube (fun u v r a b c d => futureCheck 14 15 13 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_14 :
    bitCube (fun u v r a b c d => futureCheck 14 15 14 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_15 :
    bitCube (fun u v r a b c d => futureCheck 14 15 15 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_16 :
    bitCube (fun u v r a b c d => futureCheck 14 15 16 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_17 :
    bitCube (fun u v r a b c d => futureCheck 14 15 17 u v r a b c d) = true := by
  decide

private theorem future_row_14_15_18 :
    bitCube (fun u v r a b c d => futureCheck 14 15 18 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_0 :
    bitCube (fun u v r a b c d => futureCheck 15 15 0 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_1 :
    bitCube (fun u v r a b c d => futureCheck 15 15 1 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_2 :
    bitCube (fun u v r a b c d => futureCheck 15 15 2 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_3 :
    bitCube (fun u v r a b c d => futureCheck 15 15 3 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_4 :
    bitCube (fun u v r a b c d => futureCheck 15 15 4 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_5 :
    bitCube (fun u v r a b c d => futureCheck 15 15 5 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_6 :
    bitCube (fun u v r a b c d => futureCheck 15 15 6 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_7 :
    bitCube (fun u v r a b c d => futureCheck 15 15 7 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_8 :
    bitCube (fun u v r a b c d => futureCheck 15 15 8 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_9 :
    bitCube (fun u v r a b c d => futureCheck 15 15 9 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_10 :
    bitCube (fun u v r a b c d => futureCheck 15 15 10 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_11 :
    bitCube (fun u v r a b c d => futureCheck 15 15 11 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_12 :
    bitCube (fun u v r a b c d => futureCheck 15 15 12 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_13 :
    bitCube (fun u v r a b c d => futureCheck 15 15 13 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_14 :
    bitCube (fun u v r a b c d => futureCheck 15 15 14 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_15 :
    bitCube (fun u v r a b c d => futureCheck 15 15 15 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_16 :
    bitCube (fun u v r a b c d => futureCheck 15 15 16 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_17 :
    bitCube (fun u v r a b c d => futureCheck 15 15 17 u v r a b c d) = true := by
  decide

private theorem future_row_15_15_18 :
    bitCube (fun u v r a b c d => futureCheck 15 15 18 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_0 :
    bitCube (fun u v r a b c d => futureCheck 16 15 0 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_1 :
    bitCube (fun u v r a b c d => futureCheck 16 15 1 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_2 :
    bitCube (fun u v r a b c d => futureCheck 16 15 2 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_3 :
    bitCube (fun u v r a b c d => futureCheck 16 15 3 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_4 :
    bitCube (fun u v r a b c d => futureCheck 16 15 4 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_5 :
    bitCube (fun u v r a b c d => futureCheck 16 15 5 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_6 :
    bitCube (fun u v r a b c d => futureCheck 16 15 6 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_7 :
    bitCube (fun u v r a b c d => futureCheck 16 15 7 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_8 :
    bitCube (fun u v r a b c d => futureCheck 16 15 8 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_9 :
    bitCube (fun u v r a b c d => futureCheck 16 15 9 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_10 :
    bitCube (fun u v r a b c d => futureCheck 16 15 10 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_11 :
    bitCube (fun u v r a b c d => futureCheck 16 15 11 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_12 :
    bitCube (fun u v r a b c d => futureCheck 16 15 12 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_13 :
    bitCube (fun u v r a b c d => futureCheck 16 15 13 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_14 :
    bitCube (fun u v r a b c d => futureCheck 16 15 14 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_15 :
    bitCube (fun u v r a b c d => futureCheck 16 15 15 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_16 :
    bitCube (fun u v r a b c d => futureCheck 16 15 16 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_17 :
    bitCube (fun u v r a b c d => futureCheck 16 15 17 u v r a b c d) = true := by
  decide

private theorem future_row_16_15_18 :
    bitCube (fun u v r a b c d => futureCheck 16 15 18 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_0 :
    bitCube (fun u v r a b c d => futureCheck 16 16 0 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_1 :
    bitCube (fun u v r a b c d => futureCheck 16 16 1 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_2 :
    bitCube (fun u v r a b c d => futureCheck 16 16 2 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_3 :
    bitCube (fun u v r a b c d => futureCheck 16 16 3 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_4 :
    bitCube (fun u v r a b c d => futureCheck 16 16 4 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_5 :
    bitCube (fun u v r a b c d => futureCheck 16 16 5 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_6 :
    bitCube (fun u v r a b c d => futureCheck 16 16 6 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_7 :
    bitCube (fun u v r a b c d => futureCheck 16 16 7 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_8 :
    bitCube (fun u v r a b c d => futureCheck 16 16 8 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_9 :
    bitCube (fun u v r a b c d => futureCheck 16 16 9 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_10 :
    bitCube (fun u v r a b c d => futureCheck 16 16 10 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_11 :
    bitCube (fun u v r a b c d => futureCheck 16 16 11 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_12 :
    bitCube (fun u v r a b c d => futureCheck 16 16 12 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_13 :
    bitCube (fun u v r a b c d => futureCheck 16 16 13 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_14 :
    bitCube (fun u v r a b c d => futureCheck 16 16 14 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_15 :
    bitCube (fun u v r a b c d => futureCheck 16 16 15 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_16 :
    bitCube (fun u v r a b c d => futureCheck 16 16 16 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_17 :
    bitCube (fun u v r a b c d => futureCheck 16 16 17 u v r a b c d) = true := by
  decide

private theorem future_row_16_16_18 :
    bitCube (fun u v r a b c d => futureCheck 16 16 18 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_0 :
    bitCube (fun u v r a b c d => futureCheck 17 16 0 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_1 :
    bitCube (fun u v r a b c d => futureCheck 17 16 1 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_2 :
    bitCube (fun u v r a b c d => futureCheck 17 16 2 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_3 :
    bitCube (fun u v r a b c d => futureCheck 17 16 3 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_4 :
    bitCube (fun u v r a b c d => futureCheck 17 16 4 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_5 :
    bitCube (fun u v r a b c d => futureCheck 17 16 5 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_6 :
    bitCube (fun u v r a b c d => futureCheck 17 16 6 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_7 :
    bitCube (fun u v r a b c d => futureCheck 17 16 7 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_8 :
    bitCube (fun u v r a b c d => futureCheck 17 16 8 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_9 :
    bitCube (fun u v r a b c d => futureCheck 17 16 9 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_10 :
    bitCube (fun u v r a b c d => futureCheck 17 16 10 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_11 :
    bitCube (fun u v r a b c d => futureCheck 17 16 11 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_12 :
    bitCube (fun u v r a b c d => futureCheck 17 16 12 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_13 :
    bitCube (fun u v r a b c d => futureCheck 17 16 13 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_14 :
    bitCube (fun u v r a b c d => futureCheck 17 16 14 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_15 :
    bitCube (fun u v r a b c d => futureCheck 17 16 15 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_16 :
    bitCube (fun u v r a b c d => futureCheck 17 16 16 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_17 :
    bitCube (fun u v r a b c d => futureCheck 17 16 17 u v r a b c d) = true := by
  decide

private theorem future_row_17_16_18 :
    bitCube (fun u v r a b c d => futureCheck 17 16 18 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_0 :
    bitCube (fun u v r a b c d => futureCheck 18 16 0 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_1 :
    bitCube (fun u v r a b c d => futureCheck 18 16 1 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_2 :
    bitCube (fun u v r a b c d => futureCheck 18 16 2 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_3 :
    bitCube (fun u v r a b c d => futureCheck 18 16 3 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_4 :
    bitCube (fun u v r a b c d => futureCheck 18 16 4 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_5 :
    bitCube (fun u v r a b c d => futureCheck 18 16 5 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_6 :
    bitCube (fun u v r a b c d => futureCheck 18 16 6 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_7 :
    bitCube (fun u v r a b c d => futureCheck 18 16 7 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_8 :
    bitCube (fun u v r a b c d => futureCheck 18 16 8 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_9 :
    bitCube (fun u v r a b c d => futureCheck 18 16 9 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_10 :
    bitCube (fun u v r a b c d => futureCheck 18 16 10 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_11 :
    bitCube (fun u v r a b c d => futureCheck 18 16 11 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_12 :
    bitCube (fun u v r a b c d => futureCheck 18 16 12 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_13 :
    bitCube (fun u v r a b c d => futureCheck 18 16 13 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_14 :
    bitCube (fun u v r a b c d => futureCheck 18 16 14 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_15 :
    bitCube (fun u v r a b c d => futureCheck 18 16 15 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_16 :
    bitCube (fun u v r a b c d => futureCheck 18 16 16 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_17 :
    bitCube (fun u v r a b c d => futureCheck 18 16 17 u v r a b c d) = true := by
  decide

private theorem future_row_18_16_18 :
    bitCube (fun u v r a b c d => futureCheck 18 16 18 u v r a b c d) = true := by
  decide

private theorem future_certificate (w q z u v r a b c d : Nat)
    (hCurrent : SixteenTenthSupport w q) (hz : z < 19)
    (hu : u ≤ 1) (hv : v ≤ 1) (hr : r ≤ 1) (ha : a ≤ 1)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hGuard : FutureGuard w q z u v r a b c d) :
    FutureConclusion w q z u v r a b c d := by
  have hzCases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ z = 18 := by omega
  unfold SixteenTenthSupport at hCurrent
  rcases hCurrent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 0 u v r a b c d)
        future_row_9_10_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 0 u v r a b c d →
        FutureConclusion 9 10 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 1 u v r a b c d)
        future_row_9_10_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 1 u v r a b c d →
        FutureConclusion 9 10 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 2 u v r a b c d)
        future_row_9_10_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 2 u v r a b c d →
        FutureConclusion 9 10 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 3 u v r a b c d)
        future_row_9_10_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 3 u v r a b c d →
        FutureConclusion 9 10 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 4 u v r a b c d)
        future_row_9_10_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 4 u v r a b c d →
        FutureConclusion 9 10 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 5 u v r a b c d)
        future_row_9_10_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 5 u v r a b c d →
        FutureConclusion 9 10 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 6 u v r a b c d)
        future_row_9_10_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 6 u v r a b c d →
        FutureConclusion 9 10 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 7 u v r a b c d)
        future_row_9_10_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 7 u v r a b c d →
        FutureConclusion 9 10 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 8 u v r a b c d)
        future_row_9_10_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 8 u v r a b c d →
        FutureConclusion 9 10 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 9 u v r a b c d)
        future_row_9_10_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 9 u v r a b c d →
        FutureConclusion 9 10 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 10 u v r a b c d)
        future_row_9_10_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 10 u v r a b c d →
        FutureConclusion 9 10 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 11 u v r a b c d)
        future_row_9_10_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 11 u v r a b c d →
        FutureConclusion 9 10 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 12 u v r a b c d)
        future_row_9_10_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 12 u v r a b c d →
        FutureConclusion 9 10 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 13 u v r a b c d)
        future_row_9_10_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 13 u v r a b c d →
        FutureConclusion 9 10 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 14 u v r a b c d)
        future_row_9_10_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 14 u v r a b c d →
        FutureConclusion 9 10 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 15 u v r a b c d)
        future_row_9_10_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 15 u v r a b c d →
        FutureConclusion 9 10 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 16 u v r a b c d)
        future_row_9_10_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 16 u v r a b c d →
        FutureConclusion 9 10 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 17 u v r a b c d)
        future_row_9_10_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 17 u v r a b c d →
        FutureConclusion 9 10 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 10 18 u v r a b c d)
        future_row_9_10_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 10 18 u v r a b c d →
        FutureConclusion 9 10 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 0 u v r a b c d)
        future_row_9_11_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 0 u v r a b c d →
        FutureConclusion 9 11 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 1 u v r a b c d)
        future_row_9_11_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 1 u v r a b c d →
        FutureConclusion 9 11 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 2 u v r a b c d)
        future_row_9_11_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 2 u v r a b c d →
        FutureConclusion 9 11 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 3 u v r a b c d)
        future_row_9_11_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 3 u v r a b c d →
        FutureConclusion 9 11 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 4 u v r a b c d)
        future_row_9_11_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 4 u v r a b c d →
        FutureConclusion 9 11 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 5 u v r a b c d)
        future_row_9_11_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 5 u v r a b c d →
        FutureConclusion 9 11 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 6 u v r a b c d)
        future_row_9_11_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 6 u v r a b c d →
        FutureConclusion 9 11 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 7 u v r a b c d)
        future_row_9_11_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 7 u v r a b c d →
        FutureConclusion 9 11 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 8 u v r a b c d)
        future_row_9_11_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 8 u v r a b c d →
        FutureConclusion 9 11 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 9 u v r a b c d)
        future_row_9_11_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 9 u v r a b c d →
        FutureConclusion 9 11 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 10 u v r a b c d)
        future_row_9_11_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 10 u v r a b c d →
        FutureConclusion 9 11 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 11 u v r a b c d)
        future_row_9_11_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 11 u v r a b c d →
        FutureConclusion 9 11 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 12 u v r a b c d)
        future_row_9_11_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 12 u v r a b c d →
        FutureConclusion 9 11 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 13 u v r a b c d)
        future_row_9_11_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 13 u v r a b c d →
        FutureConclusion 9 11 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 14 u v r a b c d)
        future_row_9_11_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 14 u v r a b c d →
        FutureConclusion 9 11 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 15 u v r a b c d)
        future_row_9_11_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 15 u v r a b c d →
        FutureConclusion 9 11 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 16 u v r a b c d)
        future_row_9_11_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 16 u v r a b c d →
        FutureConclusion 9 11 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 17 u v r a b c d)
        future_row_9_11_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 17 u v r a b c d →
        FutureConclusion 9 11 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 9 11 18 u v r a b c d)
        future_row_9_11_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 9 11 18 u v r a b c d →
        FutureConclusion 9 11 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 0 u v r a b c d)
        future_row_11_14_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 0 u v r a b c d →
        FutureConclusion 11 14 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 1 u v r a b c d)
        future_row_11_14_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 1 u v r a b c d →
        FutureConclusion 11 14 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 2 u v r a b c d)
        future_row_11_14_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 2 u v r a b c d →
        FutureConclusion 11 14 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 3 u v r a b c d)
        future_row_11_14_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 3 u v r a b c d →
        FutureConclusion 11 14 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 4 u v r a b c d)
        future_row_11_14_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 4 u v r a b c d →
        FutureConclusion 11 14 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 5 u v r a b c d)
        future_row_11_14_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 5 u v r a b c d →
        FutureConclusion 11 14 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 6 u v r a b c d)
        future_row_11_14_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 6 u v r a b c d →
        FutureConclusion 11 14 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 7 u v r a b c d)
        future_row_11_14_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 7 u v r a b c d →
        FutureConclusion 11 14 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 8 u v r a b c d)
        future_row_11_14_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 8 u v r a b c d →
        FutureConclusion 11 14 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 9 u v r a b c d)
        future_row_11_14_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 9 u v r a b c d →
        FutureConclusion 11 14 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 10 u v r a b c d)
        future_row_11_14_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 10 u v r a b c d →
        FutureConclusion 11 14 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 11 u v r a b c d)
        future_row_11_14_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 11 u v r a b c d →
        FutureConclusion 11 14 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 12 u v r a b c d)
        future_row_11_14_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 12 u v r a b c d →
        FutureConclusion 11 14 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 13 u v r a b c d)
        future_row_11_14_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 13 u v r a b c d →
        FutureConclusion 11 14 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 14 u v r a b c d)
        future_row_11_14_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 14 u v r a b c d →
        FutureConclusion 11 14 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 15 u v r a b c d)
        future_row_11_14_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 15 u v r a b c d →
        FutureConclusion 11 14 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 16 u v r a b c d)
        future_row_11_14_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 16 u v r a b c d →
        FutureConclusion 11 14 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 17 u v r a b c d)
        future_row_11_14_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 17 u v r a b c d →
        FutureConclusion 11 14 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 11 14 18 u v r a b c d)
        future_row_11_14_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 11 14 18 u v r a b c d →
        FutureConclusion 11 14 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 0 u v r a b c d)
        future_row_12_14_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 0 u v r a b c d →
        FutureConclusion 12 14 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 1 u v r a b c d)
        future_row_12_14_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 1 u v r a b c d →
        FutureConclusion 12 14 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 2 u v r a b c d)
        future_row_12_14_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 2 u v r a b c d →
        FutureConclusion 12 14 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 3 u v r a b c d)
        future_row_12_14_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 3 u v r a b c d →
        FutureConclusion 12 14 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 4 u v r a b c d)
        future_row_12_14_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 4 u v r a b c d →
        FutureConclusion 12 14 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 5 u v r a b c d)
        future_row_12_14_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 5 u v r a b c d →
        FutureConclusion 12 14 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 6 u v r a b c d)
        future_row_12_14_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 6 u v r a b c d →
        FutureConclusion 12 14 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 7 u v r a b c d)
        future_row_12_14_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 7 u v r a b c d →
        FutureConclusion 12 14 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 8 u v r a b c d)
        future_row_12_14_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 8 u v r a b c d →
        FutureConclusion 12 14 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 9 u v r a b c d)
        future_row_12_14_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 9 u v r a b c d →
        FutureConclusion 12 14 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 10 u v r a b c d)
        future_row_12_14_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 10 u v r a b c d →
        FutureConclusion 12 14 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 11 u v r a b c d)
        future_row_12_14_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 11 u v r a b c d →
        FutureConclusion 12 14 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 12 u v r a b c d)
        future_row_12_14_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 12 u v r a b c d →
        FutureConclusion 12 14 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 13 u v r a b c d)
        future_row_12_14_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 13 u v r a b c d →
        FutureConclusion 12 14 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 14 u v r a b c d)
        future_row_12_14_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 14 u v r a b c d →
        FutureConclusion 12 14 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 15 u v r a b c d)
        future_row_12_14_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 15 u v r a b c d →
        FutureConclusion 12 14 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 16 u v r a b c d)
        future_row_12_14_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 16 u v r a b c d →
        FutureConclusion 12 14 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 17 u v r a b c d)
        future_row_12_14_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 17 u v r a b c d →
        FutureConclusion 12 14 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 12 14 18 u v r a b c d)
        future_row_12_14_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 12 14 18 u v r a b c d →
        FutureConclusion 12 14 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 0 u v r a b c d)
        future_row_13_14_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 0 u v r a b c d →
        FutureConclusion 13 14 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 1 u v r a b c d)
        future_row_13_14_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 1 u v r a b c d →
        FutureConclusion 13 14 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 2 u v r a b c d)
        future_row_13_14_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 2 u v r a b c d →
        FutureConclusion 13 14 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 3 u v r a b c d)
        future_row_13_14_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 3 u v r a b c d →
        FutureConclusion 13 14 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 4 u v r a b c d)
        future_row_13_14_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 4 u v r a b c d →
        FutureConclusion 13 14 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 5 u v r a b c d)
        future_row_13_14_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 5 u v r a b c d →
        FutureConclusion 13 14 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 6 u v r a b c d)
        future_row_13_14_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 6 u v r a b c d →
        FutureConclusion 13 14 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 7 u v r a b c d)
        future_row_13_14_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 7 u v r a b c d →
        FutureConclusion 13 14 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 8 u v r a b c d)
        future_row_13_14_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 8 u v r a b c d →
        FutureConclusion 13 14 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 9 u v r a b c d)
        future_row_13_14_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 9 u v r a b c d →
        FutureConclusion 13 14 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 10 u v r a b c d)
        future_row_13_14_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 10 u v r a b c d →
        FutureConclusion 13 14 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 11 u v r a b c d)
        future_row_13_14_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 11 u v r a b c d →
        FutureConclusion 13 14 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 12 u v r a b c d)
        future_row_13_14_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 12 u v r a b c d →
        FutureConclusion 13 14 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 13 u v r a b c d)
        future_row_13_14_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 13 u v r a b c d →
        FutureConclusion 13 14 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 14 u v r a b c d)
        future_row_13_14_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 14 u v r a b c d →
        FutureConclusion 13 14 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 15 u v r a b c d)
        future_row_13_14_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 15 u v r a b c d →
        FutureConclusion 13 14 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 16 u v r a b c d)
        future_row_13_14_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 16 u v r a b c d →
        FutureConclusion 13 14 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 17 u v r a b c d)
        future_row_13_14_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 17 u v r a b c d →
        FutureConclusion 13 14 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 13 14 18 u v r a b c d)
        future_row_13_14_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 13 14 18 u v r a b c d →
        FutureConclusion 13 14 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 0 u v r a b c d)
        future_row_14_14_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 0 u v r a b c d →
        FutureConclusion 14 14 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 1 u v r a b c d)
        future_row_14_14_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 1 u v r a b c d →
        FutureConclusion 14 14 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 2 u v r a b c d)
        future_row_14_14_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 2 u v r a b c d →
        FutureConclusion 14 14 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 3 u v r a b c d)
        future_row_14_14_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 3 u v r a b c d →
        FutureConclusion 14 14 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 4 u v r a b c d)
        future_row_14_14_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 4 u v r a b c d →
        FutureConclusion 14 14 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 5 u v r a b c d)
        future_row_14_14_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 5 u v r a b c d →
        FutureConclusion 14 14 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 6 u v r a b c d)
        future_row_14_14_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 6 u v r a b c d →
        FutureConclusion 14 14 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 7 u v r a b c d)
        future_row_14_14_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 7 u v r a b c d →
        FutureConclusion 14 14 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 8 u v r a b c d)
        future_row_14_14_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 8 u v r a b c d →
        FutureConclusion 14 14 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 9 u v r a b c d)
        future_row_14_14_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 9 u v r a b c d →
        FutureConclusion 14 14 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 10 u v r a b c d)
        future_row_14_14_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 10 u v r a b c d →
        FutureConclusion 14 14 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 11 u v r a b c d)
        future_row_14_14_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 11 u v r a b c d →
        FutureConclusion 14 14 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 12 u v r a b c d)
        future_row_14_14_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 12 u v r a b c d →
        FutureConclusion 14 14 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 13 u v r a b c d)
        future_row_14_14_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 13 u v r a b c d →
        FutureConclusion 14 14 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 14 u v r a b c d)
        future_row_14_14_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 14 u v r a b c d →
        FutureConclusion 14 14 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 15 u v r a b c d)
        future_row_14_14_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 15 u v r a b c d →
        FutureConclusion 14 14 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 16 u v r a b c d)
        future_row_14_14_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 16 u v r a b c d →
        FutureConclusion 14 14 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 17 u v r a b c d)
        future_row_14_14_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 17 u v r a b c d →
        FutureConclusion 14 14 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 14 18 u v r a b c d)
        future_row_14_14_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 14 18 u v r a b c d →
        FutureConclusion 14 14 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 0 u v r a b c d)
        future_row_14_15_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 0 u v r a b c d →
        FutureConclusion 14 15 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 1 u v r a b c d)
        future_row_14_15_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 1 u v r a b c d →
        FutureConclusion 14 15 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 2 u v r a b c d)
        future_row_14_15_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 2 u v r a b c d →
        FutureConclusion 14 15 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 3 u v r a b c d)
        future_row_14_15_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 3 u v r a b c d →
        FutureConclusion 14 15 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 4 u v r a b c d)
        future_row_14_15_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 4 u v r a b c d →
        FutureConclusion 14 15 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 5 u v r a b c d)
        future_row_14_15_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 5 u v r a b c d →
        FutureConclusion 14 15 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 6 u v r a b c d)
        future_row_14_15_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 6 u v r a b c d →
        FutureConclusion 14 15 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 7 u v r a b c d)
        future_row_14_15_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 7 u v r a b c d →
        FutureConclusion 14 15 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 8 u v r a b c d)
        future_row_14_15_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 8 u v r a b c d →
        FutureConclusion 14 15 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 9 u v r a b c d)
        future_row_14_15_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 9 u v r a b c d →
        FutureConclusion 14 15 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 10 u v r a b c d)
        future_row_14_15_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 10 u v r a b c d →
        FutureConclusion 14 15 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 11 u v r a b c d)
        future_row_14_15_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 11 u v r a b c d →
        FutureConclusion 14 15 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 12 u v r a b c d)
        future_row_14_15_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 12 u v r a b c d →
        FutureConclusion 14 15 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 13 u v r a b c d)
        future_row_14_15_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 13 u v r a b c d →
        FutureConclusion 14 15 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 14 u v r a b c d)
        future_row_14_15_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 14 u v r a b c d →
        FutureConclusion 14 15 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 15 u v r a b c d)
        future_row_14_15_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 15 u v r a b c d →
        FutureConclusion 14 15 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 16 u v r a b c d)
        future_row_14_15_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 16 u v r a b c d →
        FutureConclusion 14 15 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 17 u v r a b c d)
        future_row_14_15_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 17 u v r a b c d →
        FutureConclusion 14 15 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 14 15 18 u v r a b c d)
        future_row_14_15_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 14 15 18 u v r a b c d →
        FutureConclusion 14 15 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 0 u v r a b c d)
        future_row_15_15_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 0 u v r a b c d →
        FutureConclusion 15 15 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 1 u v r a b c d)
        future_row_15_15_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 1 u v r a b c d →
        FutureConclusion 15 15 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 2 u v r a b c d)
        future_row_15_15_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 2 u v r a b c d →
        FutureConclusion 15 15 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 3 u v r a b c d)
        future_row_15_15_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 3 u v r a b c d →
        FutureConclusion 15 15 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 4 u v r a b c d)
        future_row_15_15_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 4 u v r a b c d →
        FutureConclusion 15 15 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 5 u v r a b c d)
        future_row_15_15_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 5 u v r a b c d →
        FutureConclusion 15 15 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 6 u v r a b c d)
        future_row_15_15_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 6 u v r a b c d →
        FutureConclusion 15 15 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 7 u v r a b c d)
        future_row_15_15_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 7 u v r a b c d →
        FutureConclusion 15 15 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 8 u v r a b c d)
        future_row_15_15_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 8 u v r a b c d →
        FutureConclusion 15 15 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 9 u v r a b c d)
        future_row_15_15_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 9 u v r a b c d →
        FutureConclusion 15 15 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 10 u v r a b c d)
        future_row_15_15_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 10 u v r a b c d →
        FutureConclusion 15 15 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 11 u v r a b c d)
        future_row_15_15_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 11 u v r a b c d →
        FutureConclusion 15 15 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 12 u v r a b c d)
        future_row_15_15_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 12 u v r a b c d →
        FutureConclusion 15 15 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 13 u v r a b c d)
        future_row_15_15_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 13 u v r a b c d →
        FutureConclusion 15 15 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 14 u v r a b c d)
        future_row_15_15_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 14 u v r a b c d →
        FutureConclusion 15 15 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 15 u v r a b c d)
        future_row_15_15_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 15 u v r a b c d →
        FutureConclusion 15 15 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 16 u v r a b c d)
        future_row_15_15_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 16 u v r a b c d →
        FutureConclusion 15 15 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 17 u v r a b c d)
        future_row_15_15_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 17 u v r a b c d →
        FutureConclusion 15 15 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 15 15 18 u v r a b c d)
        future_row_15_15_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 15 15 18 u v r a b c d →
        FutureConclusion 15 15 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 0 u v r a b c d)
        future_row_16_15_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 0 u v r a b c d →
        FutureConclusion 16 15 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 1 u v r a b c d)
        future_row_16_15_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 1 u v r a b c d →
        FutureConclusion 16 15 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 2 u v r a b c d)
        future_row_16_15_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 2 u v r a b c d →
        FutureConclusion 16 15 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 3 u v r a b c d)
        future_row_16_15_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 3 u v r a b c d →
        FutureConclusion 16 15 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 4 u v r a b c d)
        future_row_16_15_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 4 u v r a b c d →
        FutureConclusion 16 15 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 5 u v r a b c d)
        future_row_16_15_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 5 u v r a b c d →
        FutureConclusion 16 15 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 6 u v r a b c d)
        future_row_16_15_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 6 u v r a b c d →
        FutureConclusion 16 15 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 7 u v r a b c d)
        future_row_16_15_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 7 u v r a b c d →
        FutureConclusion 16 15 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 8 u v r a b c d)
        future_row_16_15_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 8 u v r a b c d →
        FutureConclusion 16 15 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 9 u v r a b c d)
        future_row_16_15_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 9 u v r a b c d →
        FutureConclusion 16 15 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 10 u v r a b c d)
        future_row_16_15_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 10 u v r a b c d →
        FutureConclusion 16 15 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 11 u v r a b c d)
        future_row_16_15_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 11 u v r a b c d →
        FutureConclusion 16 15 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 12 u v r a b c d)
        future_row_16_15_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 12 u v r a b c d →
        FutureConclusion 16 15 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 13 u v r a b c d)
        future_row_16_15_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 13 u v r a b c d →
        FutureConclusion 16 15 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 14 u v r a b c d)
        future_row_16_15_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 14 u v r a b c d →
        FutureConclusion 16 15 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 15 u v r a b c d)
        future_row_16_15_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 15 u v r a b c d →
        FutureConclusion 16 15 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 16 u v r a b c d)
        future_row_16_15_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 16 u v r a b c d →
        FutureConclusion 16 15 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 17 u v r a b c d)
        future_row_16_15_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 17 u v r a b c d →
        FutureConclusion 16 15 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 15 18 u v r a b c d)
        future_row_16_15_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 15 18 u v r a b c d →
        FutureConclusion 16 15 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 0 u v r a b c d)
        future_row_16_16_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 0 u v r a b c d →
        FutureConclusion 16 16 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 1 u v r a b c d)
        future_row_16_16_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 1 u v r a b c d →
        FutureConclusion 16 16 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 2 u v r a b c d)
        future_row_16_16_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 2 u v r a b c d →
        FutureConclusion 16 16 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 3 u v r a b c d)
        future_row_16_16_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 3 u v r a b c d →
        FutureConclusion 16 16 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 4 u v r a b c d)
        future_row_16_16_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 4 u v r a b c d →
        FutureConclusion 16 16 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 5 u v r a b c d)
        future_row_16_16_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 5 u v r a b c d →
        FutureConclusion 16 16 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 6 u v r a b c d)
        future_row_16_16_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 6 u v r a b c d →
        FutureConclusion 16 16 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 7 u v r a b c d)
        future_row_16_16_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 7 u v r a b c d →
        FutureConclusion 16 16 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 8 u v r a b c d)
        future_row_16_16_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 8 u v r a b c d →
        FutureConclusion 16 16 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 9 u v r a b c d)
        future_row_16_16_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 9 u v r a b c d →
        FutureConclusion 16 16 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 10 u v r a b c d)
        future_row_16_16_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 10 u v r a b c d →
        FutureConclusion 16 16 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 11 u v r a b c d)
        future_row_16_16_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 11 u v r a b c d →
        FutureConclusion 16 16 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 12 u v r a b c d)
        future_row_16_16_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 12 u v r a b c d →
        FutureConclusion 16 16 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 13 u v r a b c d)
        future_row_16_16_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 13 u v r a b c d →
        FutureConclusion 16 16 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 14 u v r a b c d)
        future_row_16_16_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 14 u v r a b c d →
        FutureConclusion 16 16 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 15 u v r a b c d)
        future_row_16_16_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 15 u v r a b c d →
        FutureConclusion 16 16 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 16 u v r a b c d)
        future_row_16_16_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 16 u v r a b c d →
        FutureConclusion 16 16 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 17 u v r a b c d)
        future_row_16_16_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 17 u v r a b c d →
        FutureConclusion 16 16 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 16 16 18 u v r a b c d)
        future_row_16_16_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 16 16 18 u v r a b c d →
        FutureConclusion 16 16 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 0 u v r a b c d)
        future_row_17_16_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 0 u v r a b c d →
        FutureConclusion 17 16 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 1 u v r a b c d)
        future_row_17_16_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 1 u v r a b c d →
        FutureConclusion 17 16 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 2 u v r a b c d)
        future_row_17_16_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 2 u v r a b c d →
        FutureConclusion 17 16 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 3 u v r a b c d)
        future_row_17_16_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 3 u v r a b c d →
        FutureConclusion 17 16 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 4 u v r a b c d)
        future_row_17_16_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 4 u v r a b c d →
        FutureConclusion 17 16 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 5 u v r a b c d)
        future_row_17_16_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 5 u v r a b c d →
        FutureConclusion 17 16 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 6 u v r a b c d)
        future_row_17_16_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 6 u v r a b c d →
        FutureConclusion 17 16 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 7 u v r a b c d)
        future_row_17_16_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 7 u v r a b c d →
        FutureConclusion 17 16 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 8 u v r a b c d)
        future_row_17_16_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 8 u v r a b c d →
        FutureConclusion 17 16 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 9 u v r a b c d)
        future_row_17_16_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 9 u v r a b c d →
        FutureConclusion 17 16 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 10 u v r a b c d)
        future_row_17_16_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 10 u v r a b c d →
        FutureConclusion 17 16 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 11 u v r a b c d)
        future_row_17_16_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 11 u v r a b c d →
        FutureConclusion 17 16 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 12 u v r a b c d)
        future_row_17_16_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 12 u v r a b c d →
        FutureConclusion 17 16 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 13 u v r a b c d)
        future_row_17_16_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 13 u v r a b c d →
        FutureConclusion 17 16 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 14 u v r a b c d)
        future_row_17_16_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 14 u v r a b c d →
        FutureConclusion 17 16 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 15 u v r a b c d)
        future_row_17_16_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 15 u v r a b c d →
        FutureConclusion 17 16 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 16 u v r a b c d)
        future_row_17_16_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 16 u v r a b c d →
        FutureConclusion 17 16 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 17 u v r a b c d)
        future_row_17_16_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 17 u v r a b c d →
        FutureConclusion 17 16 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 17 16 18 u v r a b c d)
        future_row_17_16_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 17 16 18 u v r a b c d →
        FutureConclusion 17 16 18 u v r a b c d) hGuard
  · rcases hzCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 0 u v r a b c d)
        future_row_18_16_0 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 0 u v r a b c d →
        FutureConclusion 18 16 0 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 1 u v r a b c d)
        future_row_18_16_1 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 1 u v r a b c d →
        FutureConclusion 18 16 1 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 2 u v r a b c d)
        future_row_18_16_2 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 2 u v r a b c d →
        FutureConclusion 18 16 2 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 3 u v r a b c d)
        future_row_18_16_3 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 3 u v r a b c d →
        FutureConclusion 18 16 3 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 4 u v r a b c d)
        future_row_18_16_4 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 4 u v r a b c d →
        FutureConclusion 18 16 4 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 5 u v r a b c d)
        future_row_18_16_5 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 5 u v r a b c d →
        FutureConclusion 18 16 5 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 6 u v r a b c d)
        future_row_18_16_6 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 6 u v r a b c d →
        FutureConclusion 18 16 6 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 7 u v r a b c d)
        future_row_18_16_7 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 7 u v r a b c d →
        FutureConclusion 18 16 7 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 8 u v r a b c d)
        future_row_18_16_8 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 8 u v r a b c d →
        FutureConclusion 18 16 8 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 9 u v r a b c d)
        future_row_18_16_9 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 9 u v r a b c d →
        FutureConclusion 18 16 9 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 10 u v r a b c d)
        future_row_18_16_10 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 10 u v r a b c d →
        FutureConclusion 18 16 10 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 11 u v r a b c d)
        future_row_18_16_11 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 11 u v r a b c d →
        FutureConclusion 18 16 11 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 12 u v r a b c d)
        future_row_18_16_12 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 12 u v r a b c d →
        FutureConclusion 18 16 12 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 13 u v r a b c d)
        future_row_18_16_13 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 13 u v r a b c d →
        FutureConclusion 18 16 13 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 14 u v r a b c d)
        future_row_18_16_14 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 14 u v r a b c d →
        FutureConclusion 18 16 14 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 15 u v r a b c d)
        future_row_18_16_15 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 15 u v r a b c d →
        FutureConclusion 18 16 15 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 16 u v r a b c d)
        future_row_18_16_16 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 16 u v r a b c d →
        FutureConclusion 18 16 16 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 17 u v r a b c d)
        future_row_18_16_17 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 17 u v r a b c d →
        FutureConclusion 18 16 17 u v r a b c d) hGuard
    · have hCheck := bitCube_at (fun u v r a b c d => futureCheck 18 16 18 u v r a b c d)
        future_row_18_16_18 u v r a b c d hu hv hr ha hb hc hd
      exact (of_decide_eq_true hCheck : FutureGuard 18 16 18 u v r a b c d →
        FutureConclusion 18 16 18 u v r a b c d) hGuard

private theorem at_most_ten_lt (L i : Nat) (hL : 15 ≤ L) (hi : i ≤ 10) :
    i < L := by
  omega

private theorem at_most_ten_le (L i : Nat) (hL : 15 ≤ L) (hi : i ≤ 10) :
    i ≤ L := by
  omega

private theorem weaken_width (L : Nat) (hL : 17 ≤ L) : 15 ≤ L := by
  omega

private theorem next_width_bound (L : Nat) (hL : 17 ≤ L) : 15 ≤ L + 1 := by
  omega

private theorem row_bit (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (i : Nat) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

private theorem low_step (q : Nat → Nat) (i : Nat) :
    carry q (i + 1) = (q i + carry q i) / 10 := by
  rfl

private theorem high_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) :
    carry q (L - i) = (q i + carry q (L - (i + 1))) / 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    (folded_carry_transition q L i hi hq.2.2.2.1).2

private theorem ng_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - (i + 1))) % 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    folded_emission_no_overflow q L i hi hq.2.2.2.1 hc

private theorem grow_step (q : Nat → Nat) (L i : Nat)
    (hi : i + 1 < L) (hq : Admissible L q) (hc : carry q L = 1) :
    nextColumns q L (i + 1) =
      (q (i + 1) + carry q (i + 1)) % 10 +
      (q i + carry q (L - (i + 1))) % 10 := by
  have hi' : i < L := Nat.lt_trans (Nat.lt_succ_self i) hi
  have he := folded_emission_overflow q L (i + 1) hi hc
  rw [folded_delay_update q L i hi' hq.2.2.2.1] at he
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using he

private theorem small_sum_div (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by
  omega


private theorem sixteen_div (a : Nat) (ha : a ≤ 1) :
    (16 + a) / 10 = 1 := by omega

private theorem twelve_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (12 + a + b) / 10 = 1 := by omega

private theorem first_sixteen (a : Nat) (ha : a ≤ 1) :
    (16 + 0) % 10 + (16 + a) % 10 = 12 + a := by omega

private theorem second_sixteen (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (12 + a + 0) % 10 + (12 + a + b) % 10 = 4 + 2 * a + b := by omega

private theorem third_sixteen (a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (4 + 2 * a + b + 1) % 10 + (4 + 2 * a + b + c) % 10 =
      9 + 4 * a + 2 * b + c := by omega

private theorem six_emission (b : Nat) (hb : b ≤ 1) :
    (6 + b) % 10 + (6 + 1) % 10 = 13 + b := by omega

private theorem thirteen_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (13 + a + b) / 10 = 1 := by omega

private theorem four_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (4 + 2 * a + b + 1) / 10 = 0 := by omega


private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega


private theorem actual_future_constraints
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    :
    (∀ i, i + 1 < L + 1 →
      Compatible (nextColumns (Q (columnSum d L) L) L i)
        (nextColumns (Q (columnSum d L) L) L (i + 1))) ∧
    (∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) i ≤ 9) := by
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hcU
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hBcan : Canonical (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) := by
    have h := canonical_next_overflow (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ
      (by rw [← hQrow]; exact hg)
    simpa only [← hQrow] using h
  have hBrow : nextColumns (Q (columnSum d L) L) L =
      columnSum (extended (Q (columnSum d L) L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  constructor
  · intro i hi
    have hcompat := canonical_three_nongrowth_adjacent
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7 i hi
    simpa only [← hBrow] using hcompat
  · have hsmall := canonical_three_nongrowth_small
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7
    simpa only [← hBrow] using hsmall

private theorem actual_tail_with_low_carries
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hU5 : U 5 = 8) (hU6 : U 6 = 3) (hU7 : U 7 = 4)
    (hU8 : U 8 = 9) (hU9 : U 9 = 16) :
    carry U 10 = 1 ∧ carry (T U L) 10 = 1 ∧ carry (R U L) 10 = 0 ∧
    Q U L 9 = 9 + 4 * carry U (L - 10) +
      2 * carry (T U L) (L - 10) + carry (R U L) (L - 10) ∧
    T U L 10 = (U 10 + 1) % 10 + (U 10 + carry U (L - 11)) % 10 ∧
    R U L 10 = (T U L 10 + 1) % 10 +
      (T U L 10 + carry (T U L) (L - 11)) % 10 ∧
    Q U L 10 = (R U L 10 + 0) % 10 +
      (R U L 10 + carry (R U L) (L - 11)) % 10 := by
  have hL15 := weaken_width L hL
  have hi6 : 6 < L := at_most_ten_lt L 6 hL15 (by decide)
  have hi7 : 7 < L := at_most_ten_lt L 7 hL15 (by decide)
  have hi8 : 8 < L := at_most_ten_lt L 8 hL15 (by decide)
  have hi9 : 9 < L := at_most_ten_lt L 9 hL15 (by decide)
  have hi10 : 10 < L := at_most_ten_lt L 10 hL15 (by decide)
  let a := carry U (L - 10)
  let b := carry (T U L) (L - 10)
  let c := carry (R U L) (L - 10)
  have ha : a ≤ 1 := row_bit U L hU (L - 10) (Nat.sub_le L 10)
  have hb : b ≤ 1 := row_bit (T U L) L hT (L - 10) (Nat.sub_le L 10)
  have hc : c ≤ 1 := row_bit (R U L) L hR (L - 10) (Nat.sub_le L 10)
  have hU5bit := row_bit U L hU 5 (at_most_ten_le L 5 hL15 (by decide))
  have hULow6 : carry U 6 = 0 := by
    change (U 5 + carry U 5) / 10 = 0
    rw [hU5]
    exact small_sum_div 8 (carry U 5) (by decide) hU5bit
  have hULow7 : carry U 7 = 0 := by
    rw [low_step U 6, hU6, hULow6]
  have hULow8 : carry U 8 = 0 := by
    rw [low_step U 7, hU7, hULow7]
  have hULow9 : carry U 9 = 0 := by
    rw [low_step U 8, hU8, hULow8]
  have hULow10 : carry U 10 = 1 := by
    rw [low_step U 9, hU9, hULow9]
  have hUHigh9 : carry U (L - 9) = 1 := by
    have h := high_step U L 9 hi9 hU
    rw [hU9] at h
    exact h.trans (sixteen_div a ha)
  have hUHigh8 : carry U (L - 8) = 1 := by
    rw [high_step U L 8 hi8 hU, hU8, hUHigh9]
  have hUHigh7 : carry U (L - 7) = 0 := by
    rw [high_step U L 7 hi7 hU, hU7, hUHigh8]
  have hT6 : T U L 6 = 6 := by
    have h := ng_step U L 6 hi6 hU hcU
    rw [hU6, hULow6, hUHigh7] at h
    exact h
  have hT7 : T U L 7 = 9 := by
    have h := ng_step U L 7 hi7 hU hcU
    rw [hU7, hULow7, hUHigh8] at h
    exact h
  have hT8 : T U L 8 = 9 := by
    have h := ng_step U L 8 hi8 hU hcU
    rw [hU8, hULow8, hUHigh9] at h
    exact h
  have hT9 : T U L 9 = 12 + a := by
    have h := ng_step U L 9 hi9 hU hcU
    rw [hU9, hULow9] at h
    exact h.trans (first_sixteen a ha)
  have hT6bit := row_bit (T U L) L hT 6 (Nat.le_of_lt hi6)
  have hTLow7 : carry (T U L) 7 = 0 := by
    rw [low_step (T U L) 6, hT6]
    exact small_sum_div 6 (carry (T U L) 6) (by decide) hT6bit
  have hTLow8 : carry (T U L) 8 = 0 := by
    rw [low_step (T U L) 7, hT7, hTLow7]
  have hTLow9 : carry (T U L) 9 = 0 := by
    rw [low_step (T U L) 8, hT8, hTLow8]
  have hTLow10 : carry (T U L) 10 = 1 := by
    rw [low_step (T U L) 9, hT9, hTLow9]
    exact twelve_div a 0 ha (by decide)
  have hTHigh9 : carry (T U L) (L - 9) = 1 := by
    have h := high_step (T U L) L 9 hi9 hT
    rw [hT9] at h
    exact h.trans (twelve_div a b ha hb)
  have hTHigh8 : carry (T U L) (L - 8) = 1 := by
    rw [high_step (T U L) L 8 hi8 hT, hT8, hTHigh9]
  have hTHigh7 : carry (T U L) (L - 7) = 1 := by
    rw [high_step (T U L) L 7 hi7 hT, hT7, hTHigh8]
  have hR6 : R U L 6 = 13 + carry (T U L) 6 := by
    have h := ng_step (T U L) L 6 hi6 hT hcT
    rw [hT6, hTHigh7] at h
    exact h.trans (six_emission (carry (T U L) 6) hT6bit)
  have hR7 : R U L 7 = 9 := by
    have h := ng_step (T U L) L 7 hi7 hT hcT
    rw [hT7, hTLow7, hTHigh8] at h
    exact h
  have hR8 : R U L 8 = 9 := by
    have h := ng_step (T U L) L 8 hi8 hT hcT
    rw [hT8, hTLow8, hTHigh9] at h
    exact h
  have hR9 : R U L 9 = 4 + 2 * a + b := by
    have h := ng_step (T U L) L 9 hi9 hT hcT
    rw [hT9, hTLow9] at h
    exact h.trans (second_sixteen a b ha hb)
  have hR6bit := row_bit (R U L) L hR 6 (Nat.le_of_lt hi6)
  have hRLow7 : carry (R U L) 7 = 1 := by
    rw [low_step (R U L) 6, hR6]
    exact thirteen_div (carry (T U L) 6) (carry (R U L) 6) hT6bit hR6bit
  have hRLow8 : carry (R U L) 8 = 1 := by
    rw [low_step (R U L) 7, hR7, hRLow7]
  have hRLow9 : carry (R U L) 9 = 1 := by
    rw [low_step (R U L) 8, hR8, hRLow8]
  have hRLow10 : carry (R U L) 10 = 0 := by
    rw [low_step (R U L) 9, hR9, hRLow9]
    exact four_div a b ha hb
  have hQ9 : Q U L 9 = 9 + 4 * a + 2 * b + c := by
    have h := ng_step (R U L) L 9 hi9 hR hcR
    rw [hR9, hRLow9] at h
    exact h.trans (third_sixteen a b c ha hb hc)
  have hT10 := ng_step U L 10 hi10 hU hcU
  rw [hULow10] at hT10
  have hR10 := ng_step (T U L) L 10 hi10 hT hcT
  rw [hTLow10] at hR10
  have hQ10 := ng_step (R U L) L 10 hi10 hR hcR
  rw [hRLow10] at hQ10
  exact ⟨hULow10, hTLow10, hRLow10, hQ9, hT10, hR10, hQ10⟩

private theorem active_index (N i : Nat) (hN : 15 ≤ N) (hi : i ≤ 12) :
    i < N := by omega

private theorem grown_width (V W : Nat) (hV : 15 ≤ V) (hWV : W = V + 1) :
    15 ≤ W := by omega

private theorem current_not_ten (w q : Nat) (h : SixteenTenthSupport w q) :
    w ≠ 10 := by
  unfold SixteenTenthSupport at h
  omega

private theorem current_q_bounds (w q : Nat) (h : SixteenTenthSupport w q) :
    10 ≤ q ∧ q ≤ 16 := by
  unfold SixteenTenthSupport at h
  omega

private theorem incoming_eighteen_bound (w z : Nat)
    (h : SixteenIncomingEleventhSupport w z) (hw : w = 18) : z ≤ 9 := by
  unfold SixteenIncomingEleventhSupport at h
  omega

private theorem a10_low_scalar (x y : Nat)
    (hx : x = 2 ∨ x = 11) (hy : y = 6 ∨ y = 15) :
    (x + (y + 1) / 10) / 10 = x / 10 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private theorem incoming_actual
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA8 : A 8 = 6 ∨ A 8 = 15) (hA9 : A 9 = 2 ∨ A 9 = 11)
    (hALow9 : carry A 9 = (A 8 + 1) / 10)
    (hPLow10 : carry P 10 = 0)
    (hU10 : U 10 = P 10 % 10 + 8 + carry P (W - 10))
    (hNotTen : U 10 ≠ 10) :
    SixteenIncomingEleventhSupport (U 10) (U 11) ∧
    carry A 10 = A 9 / 10 ∧ carry P 11 = P 10 / 10 ∧
    U 11 = (P 11 + carry P 11) % 10 + (P 10 + carry P (W - 11)) % 10 ∧
    carry P (W - 11) = (P 11 + carry P (W - 12)) / 10 := by
  have hW := grown_width V W hV hWV
  have hi10A := active_index V 10 hV (by decide)
  have hi11A := active_index V 11 hV (by decide)
  have hi10P := active_index W 10 hW (by decide)
  have hi11P := active_index W 11 hW (by decide)
  have hALow10 : carry A 10 = A 9 / 10 := by
    rw [low_step A 9, hALow9]
    exact a10_low_scalar (A 9) (A 8) hA9 hA8
  have hALow11 : carry A 11 = (A 10 + A 9 / 10) / 10 := by
    rw [low_step A 10, hALow10]
  have hAHigh11 := high_step A V 11 hi11A hA
  have hAHigh10 := high_step A V 10 hi10A hA
  have hP10model :
      P 10 = incomingP10 (A 9) (A 10) (A 11) (carry A (V - 12)) := by
    have h := grow_step A V 9 hi10A hA hGrowA
    rw [hAP 10 (Nat.lt_trans hi10A (Nat.lt_succ_self V)),
      hALow10, hAHigh10, hAHigh11] at h
    exact h
  have hP11model :
      P 11 = incomingP11 (A 9) (A 10) (A 11) (carry A (V - 12)) := by
    have h := grow_step A V 10 hi11A hA hGrowA
    rw [hAP 11 (Nat.lt_trans hi11A (Nat.lt_succ_self V)),
      hALow11, hAHigh11] at h
    exact h
  have hPLow11 : carry P 11 = P 10 / 10 := by
    rw [low_step P 10, hPLow10, Nat.add_zero]
  have hPHigh11 := high_step P W 11 hi11P hP
  have hUemit11 :
      U 11 = (P 11 + carry P 11) % 10 + (P 10 + carry P (W - 11)) % 10 := by
    have h := grow_step P W 10 hi11P hP hGrowP
    rw [hPU 11 (Nat.lt_trans hi11P (Nat.lt_succ_self W))] at h
    exact h
  have hWmodel :
      U 10 = incomingW (A 9) (A 10) (A 11)
        (carry A (V - 12)) (carry P (W - 12)) := by
    have h := hU10
    rw [high_step P W 10 hi10P hP, hPHigh11, hP10model, hP11model] at h
    exact h
  have hZmodel :
      U 11 = incomingZ (A 9) (A 10) (A 11)
        (carry A (V - 12)) (carry P (W - 12)) := by
    have h := hUemit11
    rw [hPLow11, hPHigh11, hP10model, hP11model] at h
    exact h
  have hCertificate := incoming_certificate (A 9) (A 10) (A 11)
    (carry A (V - 12)) (carry P (W - 12)) hA9
    (Nat.lt_succ_of_le (hA.2.2.1 10 hi10A))
    (Nat.lt_succ_of_le (hA.2.2.1 11 hi11A))
    (row_bit A V hA (V - 12) (Nat.sub_le V 12))
    (row_bit P W hP (W - 12) (Nat.sub_le W 12))
  rw [← hWmodel, ← hZmodel] at hCertificate
  have hSupport : SixteenIncomingEleventhSupport (U 10) (U 11) :=
    hCertificate.resolve_left hNotTen
  exact ⟨hSupport, hALow10, hPLow11, hUemit11, hPHigh11⟩

private theorem q_div_one (q b : Nat) (hq0 : 10 ≤ q) (hq1 : q ≤ 16)
    (hb : b ≤ 1) : (q + b) / 10 = 1 := by omega

private theorem physical_refinement
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L) (hU : Admissible L U)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hU5 : U 5 = 8) (hU6 : U 6 = 3) (hU7 : U 7 = 4)
    (hU8 : U 8 = 9) (hU9 : U 9 = 16) (hQ8 : Q U L 8 = 9)
    (hLowQ9 : carry (Q U L) 9 = 0)
    (hCurrent : SixteenTenthSupport (U 10) (Q U L 9))
    (hIncoming : SixteenIncomingEleventhSupport (U 10) (U 11))
    (hAdjacent9 : Compatible (nextColumns (Q U L) L 9) (nextColumns (Q U L) L 10))
    (hAdjacent10 : Compatible (nextColumns (Q U L) L 10) (nextColumns (Q U L) L 11)) :
    SixteenEleventhSupport (U 10) (Q U L 9) (U 11) (Q U L 10) ∧
    SixteenEleventhCarrySupport (U 10) (Q U L 9) (U 11) (Q U L 10)
      (carry U (L - 11)) (carry (T U L) (L - 11)) (carry (R U L) (L - 11))
      (carry U (L - 12)) (carry (T U L) (L - 12)) (carry (R U L) (L - 12))
      (Q U L 11) (carry (Q U L) (L - 11)) (carry (Q U L) (L - 10)) := by
  have hT : Admissible L (T U L) := by
    simpa only [nextWidth, hcU, if_true] using NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [nextWidth, hcT, if_true] using NormalizationBridge.admissible_next (T U L) L hT
  have hQad : Admissible L (Q U L) := by
    simpa only [nextWidth, hcR, if_true] using NormalizationBridge.admissible_next (R U L) L hR
  have hL15 := weaken_width L hL
  have hi9 := active_index L 9 hL15 (by decide)
  have hi10 := active_index L 10 hL15 (by decide)
  have hi11 := active_index L 11 hL15 (by decide)
  let u := carry U (L - 11)
  let v := carry (T U L) (L - 11)
  let r := carry (R U L) (L - 11)
  let a := carry U (L - 12)
  let b := carry (T U L) (L - 12)
  let c := carry (R U L) (L - 12)
  let d := carry (Q U L) (L - 12)
  let p := tailPorts (U 10) (Q U L 9) (U 11) u v r a b c d
  obtain ⟨hULow10,hTLow10,hRLow10,hQ9,hT10,hR10,hQ10⟩ :=
    actual_tail_with_low_carries U L hL hU hT hR hcU hcT hcR hU5 hU6 hU7 hU8 hU9
  have hpT10 : p.t10 = T U L 10 := by
    change (U 10 + 1) % 10 + (U 10 + u) % 10 = T U L 10
    exact hT10.symm
  have hpR10 : p.r10 = R U L 10 := by
    change (p.t10 + 1) % 10 + (p.t10 + v) % 10 = R U L 10
    rw [hpT10]
    exact hR10.symm
  have hpQ10 : p.q10 = Q U L 10 := by
    change p.r10 % 10 + (p.r10 + r) % 10 = Q U L 10
    rw [hpR10]
    exact hQ10.symm
  have hULow11 : carry U 11 = (U 10 + 1) / 10 := by
    rw [low_step U 10, hULow10]
  have hTLow11 : carry (T U L) 11 = (T U L 10 + 1) / 10 := by
    rw [low_step (T U L) 10, hTLow10]
  have hRLow11 : carry (R U L) 11 = R U L 10 / 10 := by
    rw [low_step (R U L) 10, hRLow10, Nat.add_zero]
  have hpT11 : p.t11 = T U L 11 := by
    have h := ng_step U L 11 hi11 hU hcU
    rw [hULow11] at h
    exact h.symm
  have hpR11 : p.r11 = R U L 11 := by
    change (p.t11 + (p.t10 + 1) / 10) % 10 + (p.t11 + b) % 10 = R U L 11
    rw [hpT11, hpT10]
    have h := ng_step (T U L) L 11 hi11 hT hcT
    rw [hTLow11] at h
    exact h.symm
  have hpQ11 : p.q11 = Q U L 11 := by
    change (p.r11 + p.r10 / 10) % 10 + (p.r11 + c) % 10 = Q U L 11
    rw [hpR11, hpR10]
    have h := ng_step (R U L) L 11 hi11 hR hcR
    rw [hRLow11] at h
    exact h.symm
  have hpCalcQ9 : p.calcQ9 = Q U L 9 := by
    change 9 + 4 * ((U 10 + u) / 10) +
      2 * ((p.t10 + v) / 10) + (p.r10 + r) / 10 = Q U L 9
    rw [hpT10, hpR10, ← high_step U L 10 hi10 hU,
      ← high_step (T U L) L 10 hi10 hT, ← high_step (R U L) L 10 hi10 hR]
    exact hQ9.symm
  have hpCalcU11 : p.calcU11 = u := by
    exact (high_step U L 11 hi11 hU).symm
  have hpCalcT11 : p.calcT11 = v := by
    change (p.t11 + b) / 10 = v
    rw [hpT11]
    exact (high_step (T U L) L 11 hi11 hT).symm
  have hpCalcR11 : p.calcR11 = r := by
    change (p.r11 + c) / 10 = r
    rw [hpR11]
    exact (high_step (R U L) L 11 hi11 hR).symm
  have hpQh11 : p.qh11 = carry (Q U L) (L - 11) := by
    change (p.q11 + d) / 10 = carry (Q U L) (L - 11)
    rw [hpQ11]
    exact (high_step (Q U L) L 11 hi11 hQad).symm
  have hpQh10 : p.qh10 = carry (Q U L) (L - 10) := by
    change (p.q10 + p.qh11) / 10 = carry (Q U L) (L - 10)
    rw [hpQ10, hpQh11]
    exact (high_step (Q U L) L 10 hi10 hQad).symm
  obtain ⟨hqlo,hqhi⟩ := current_q_bounds (U 10) (Q U L 9) hCurrent
  have hLowQ10 : carry (Q U L) 10 = 1 := by
    rw [low_step (Q U L) 9, hLowQ9]
    exact q_div_one (Q U L 9) 0 hqlo hqhi (by decide)
  have hLowQ11 : carry (Q U L) 11 = (Q U L 10 + 1) / 10 := by
    rw [low_step (Q U L) 10, hLowQ10]
  have hQHigh9 : carry (Q U L) (L - 9) = 1 := by
    rw [high_step (Q U L) L 9 hi9 hQad]
    exact q_div_one (Q U L 9) (carry (Q U L) (L - 10)) hqlo hqhi
      (row_bit (Q U L) L hQad (L - 10) (Nat.sub_le L 10))
  have hpB9 : p.b9 = nextColumns (Q U L) L 9 := by
    have h := grow_step (Q U L) L 8 hi9 hQad hg
    rw [hLowQ9, hQ8, hQHigh9, Nat.add_zero] at h
    exact h.symm
  have hpB10 : p.b10 = nextColumns (Q U L) L 10 := by
    change (p.q10 + 1) % 10 + (Q U L 9 + p.qh10) % 10 =
      nextColumns (Q U L) L 10
    rw [hpQ10, hpQh10]
    have h := grow_step (Q U L) L 9 hi10 hQad hg
    rw [hLowQ10] at h
    exact h.symm
  have hpB11 : p.b11 = nextColumns (Q U L) L 11 := by
    change (p.q11 + (p.q10 + 1) / 10) % 10 + (p.q10 + p.qh11) % 10 =
      nextColumns (Q U L) L 11
    rw [hpQ11, hpQ10, hpQh11]
    have h := grow_step (Q U L) L 10 hi11 hQad hg
    rw [hLowQ11] at h
    exact h.symm
  have hGuard : FutureGuard (U 10) (Q U L 9) (U 11) u v r a b c d := by
    change p.calcQ9 = Q U L 9 ∧ p.calcU11 = u ∧ p.calcT11 = v ∧
      p.calcR11 = r ∧ SixteenIncomingEleventhSupport (U 10) (U 11) ∧
      Compatible p.b9 p.b10 ∧ Compatible p.b10 p.b11
    refine ⟨hpCalcQ9,hpCalcU11,hpCalcT11,hpCalcR11,hIncoming,?_,?_⟩
    · rw [hpB9, hpB10]
      exact hAdjacent9
    · rw [hpB10, hpB11]
      exact hAdjacent10
  have hCertificate := future_certificate (U 10) (Q U L 9) (U 11) u v r a b c d
    hCurrent (Nat.lt_succ_of_le (hU.2.2.1 11 hi11))
    (row_bit U L hU (L - 11) (Nat.sub_le L 11))
    (row_bit (T U L) L hT (L - 11) (Nat.sub_le L 11))
    (row_bit (R U L) L hR (L - 11) (Nat.sub_le L 11))
    (row_bit U L hU (L - 12) (Nat.sub_le L 12))
    (row_bit (T U L) L hT (L - 12) (Nat.sub_le L 12))
    (row_bit (R U L) L hR (L - 12) (Nat.sub_le L 12))
    (row_bit (Q U L) L hQad (L - 12) (Nat.sub_le L 12)) hGuard
  change SixteenEleventhSupport (U 10) (Q U L 9) (U 11) p.q10 ∧
    SixteenEleventhCarrySupport (U 10) (Q U L 9) (U 11) p.q10
      u v r a b c p.q11 p.qh11 p.qh10 at hCertificate
  rw [hpQ10, hpQ11, hpQh11, hpQh10] at hCertificate
  exact hCertificate

private theorem actual_six_is_three
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 → columnSum d L 6 = 3 := by
  intro hUfour hUfive
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_, _, _, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8) (hUfour ▸ hsmall))
  · rcases hCases with hEight | hNine
    · exact hEight.2.1
    · exact False.elim ((by decide : (8 : Nat) ≠ 9) (hUfive.symm.trans hNine.1))

/-- Correlated Eleventh continuation of the SAME pending Eight16 actual history.
All five branch restrictions stay in the conclusion. -/
theorem actual196_0001000_ten_eight_four_nine_sixteen_eleventh
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 16 →
    17 ≤ L ∧ columnSum d L 6 = 3 ∧ Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧
    Q (columnSum d L) L 8 = 9 ∧ carry (Q (columnSum d L) L) 9 = 0 ∧
    9 ≤ columnSum d L 10 ∧ columnSum d L 10 ≤ 18 ∧
    SixteenTenthSupport (columnSum d L 10) (Q (columnSum d L) L 9) ∧
    SixteenIncomingEleventhSupport (columnSum d L 10) (columnSum d L 11) ∧
    ((columnSum d L 10) = 18 → (columnSum d L 11) ≤ 9) ∧
    SixteenEleventhSupport (columnSum d L 10) (Q (columnSum d L) L 9) (columnSum d L 11) (Q (columnSum d L) L 10) ∧
    SixteenEleventhCarrySupport (columnSum d L 10) (Q (columnSum d L) L 9) (columnSum d L 11) (Q (columnSum d L) L 10)
      (carry (columnSum d L) (L - 11)) (carry (T (columnSum d L) L) (L - 11)) (carry (R (columnSum d L) L) (L - 11))
      (carry (columnSum d L) (L - 12)) (carry (T (columnSum d L) L) (L - 12)) (carry (R (columnSum d L) L) (L - 12))
      (Q (columnSum d L) L 11) (carry (Q (columnSum d L) L) (L - 11)) (carry (Q (columnSum d L) L) (L - 10)) ∧
    (∃ (a p : Nat → Nat) (V W : Nat),
      Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
      15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
      (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
      (columnSum a V 8 = 6 ∨ columnSum a V 8 = 15) ∧
      (columnSum a V 9 = 2 ∨ columnSum a V 9 = 11) ∧
      columnSum p W 8 = 8 ∧ columnSum p W 9 = 8 ∧
      1 ≤ columnSum p W 10 ∧ columnSum p W 10 ≤ 12 ∧
      carry (columnSum a V) 9 = (columnSum a V 8 + 1) / 10 ∧
      carry (columnSum p W) 9 = 0 ∧ carry (columnSum p W) 10 = 0 ∧
      columnSum d L 10 = columnSum p W 10 % 10 + 8 +
        carry (columnSum p W) (W - 10) ∧
      carry (columnSum p W) (W - 10) =
        (columnSum p W 10 + carry (columnSum p W) (W - 11)) / 10 ∧
      carry (columnSum a V) 10 = columnSum a V 9 / 10 ∧
      carry (columnSum p W) 11 = columnSum p W 10 / 10 ∧
      columnSum d L 11 = (columnSum p W 11 + carry (columnSum p W) 11) % 10 +
        (columnSum p W 10 + carry (columnSum p W) (W - 11)) % 10 ∧
      carry (columnSum p W) (W - 11) =
        (columnSum p W 11 + carry (columnSum p W) (W - 12)) / 10) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrior :=
    OuterElevenTenEightFourNineSixteen.actual196_0001000_ten_eight_four_nine_sixteen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hL17,hQsix,hQseven,hQeight,hLowQ9,hU10lo,hU10hi,hCurrent,hHistory⟩ := hPrior
  obtain ⟨a,p,V,W,ha,hp,hV15,hWV,hLW,hGrowA,hGrowP,hAP,hPU,
    hA8,hA9,hP8,hP9,hP10lo,hP10hi,hALow9,hPLow9,hPLow10,hUemit10,hPHigh10⟩ := hHistory
  have hAad : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
  have hPad : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  obtain ⟨hIncoming,hALow10,hPLow11,hUemit11,hPHigh11⟩ :=
    incoming_actual (columnSum a V) (columnSum p W) (columnSum d L) V W
      hAad hPad hV15 hWV hGrowA hGrowP hAP hPU hA8 hA9 hALow9 hPLow10 hUemit10
      (current_not_ten (columnSum d L 10) (Q (columnSum d L) L 9) hCurrent)
  have hUsix := actual_six_is_three t ht d L hcan hL hcU hcT hcR hQ hg
    h0 h1 h2 hpal hQone hUthree hUfour hUfive
  have hUad : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hi10 := active_index L 10 (weaken_width L hL17) (by decide)
  have hi11 := active_index L 11 (weaken_width L hL17) (by decide)
  obtain ⟨hSupport,hCuts⟩ :=
    physical_refinement (columnSum d L) L hL17 hUad hcU hcT hcR hg
      hUfive hUsix hUseven hUeight hUnine hQeight hLowQ9 hCurrent hIncoming
      (hFuture.1 9 (Nat.lt_trans hi10 (Nat.lt_succ_self L)))
      (hFuture.1 10 (Nat.lt_trans hi11 (Nat.lt_succ_self L)))
  refine ⟨hL17,hUsix,hQsix,hQseven,hQeight,hLowQ9,hU10lo,hU10hi,
    hCurrent,hIncoming,?_,hSupport,hCuts,?_⟩
  · intro hw
    exact incoming_eighteen_bound (columnSum d L 10) (columnSum d L 11) hIncoming hw
  · exact ⟨a,p,V,W,ha,hp,hV15,hWV,hLW,hGrowA,hGrowP,hAP,hPU,
      hA8,hA9,hP8,hP9,hP10lo,hP10hi,hALow9,hPLow9,hPLow10,hUemit10,hPHigh10,
      hALow10,hPLow11,hUemit11,hPHigh11⟩

#print axioms actual196_0001000_ten_eight_four_nine_sixteen_eleventh

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh
