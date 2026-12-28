import NormalSixteenFiveUpperFour

namespace P196.Research.NormalSixteenUpperFourSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor P196.Research.UniformOneBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalSixteenExit

open P196.Research.NormalSixteenZeroCutExclusion

open P196.Research.NormalSixteenLowerWrapSuccessor
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NormalSixteenComplementaryEntry

open P196.Research.NormalSixteenEighteenFilter

open P196.Research.NormalSixteenTerminalRoom

open P196.Research.NormalSixteenNineFilter

open P196.Research.NormalSixteenNextAncestor

open P196.Research.NormalSixteenNineReturn
open P196.Research.ComplementaryFutureNineEighteenNine

open P196.Research.NormalSixteenEighteenNineExclusion

open P196.Research.NormalSixteenEighteenAncestors

open P196.Research.NormalSixteenEighteenFutureSupport

open P196.Research.NormalSixteenEighteenFiveExclusion

open P196.Research.NormalSixteenTwelveMatchedReturn

open P196.Research.NormalSixteenZeroFutureReturn

open P196.Research.NormalSixteenZeroReturnRecurrence

open P196.Research.NormalSixteenZeroSuccessorAncestors

open P196.Research.NormalSixteenZeroNextNineExclusion

open P196.Research.NormalSixteenEighteenReturnSuccessor

open P196.Research.NormalSixteenEighteenFiveReturn

open P196.Research.NormalSixteenFiveNextPorts

open P196.Research.NormalSixteenFiveUpperFour

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/01-row_bit.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 01 row_bit\n"
  out.flush

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/02-row_high.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 02 row_high\n"
  out.flush

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/03-row_low.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 03 row_low\n"
  out.flush

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/04-row_ng.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 04 row_ng\n"
  out.flush

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/05-row_grow.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 05 row_grow\n"
  out.flush

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/06-bit_cases.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 06 bit_cases\n"
  out.flush

private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega
#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/07-nine_cut_scalar.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 07 nine_cut_scalar\n"
  out.flush

private theorem nine_cut_scalar (a : Nat) (ha : a ≤ 1) :
    (9 + a) / 10 = a := by
  rcases bit_cases a ha with rfl | rfl <;> decide

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/08-four_selected_row.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 08 four_selected_row\n"
  out.flush

private theorem four_selected_row (u t r q a b c : Nat)
    (rows : FiveNextRows u t r q a b c) (hu : u = 4) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases rows with h | h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨urow,trow,rrow,qrow,arow,brow,crow⟩ := h
  all_goals first | omega | exact ⟨trow,rrow,qrow,arow,brow,crow⟩

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/09-UpperFourNextRows.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 09 UpperFourNextRows\n"
  out.flush

def UpperFourNextRows (u t r q a b c : Nat) : Prop :=
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 10 ∧ t = 1 ∧ r = 4 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 10 ∧ t = 1 ∧ r = 4 ∧ q = 10 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 11 ∧ t = 2 ∧ r = 5 ∧ q = 11 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 11 ∧ t = 2 ∧ r = 6 ∧ q = 14 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 11 ∧ t = 3 ∧ r = 7 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 11 ∧ t = 3 ∧ r = 7 ∧ q = 16 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 12 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 14 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0)

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/10-upper_four_next_scalar.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 10 upper_four_next_scalar\n"
  out.flush

private theorem upper_four_next_scalar (u t r q a b c : Nat)
    (hlo : 9 ≤ u) (hhi : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (u + a) / 10 = 1) (hT : (t + b) / 10 = 0) (hR : (r + c) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10)
    (values : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    UpperFourNextRows u t r q a b c ∧
    (u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 14) := by
  have choices : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by
    clear ha hb hc hU hT hR et er eq values
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> subst q <;>
    simp [UpperFourNextRows] at hU hT hR values ⊢

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/11-upper_nine_ancestor_scalar.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 11 upper_nine_ancestor_scalar\n"
  out.flush

private theorem upper_nine_ancestor_scalar (a delta p u : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (back : 1 = (a + delta) / 10)
    (hp : p = a % 10) (hu : u = (p + 1) % 10 + 9)
    (values : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 14) :
    (p = 9 ∨ p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 4) ∧
    (u = 9 → a = 9 ∧ p = 9 ∧ a / 10 = 0 ∧ delta = 1) ∧
    (u ≠ 9 → a = u ∧ p + 10 = u ∧ a / 10 = 1 ∧ (p + 1) / 10 = 0) := by
  have choices : a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨
      a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by
    clear hp hu values
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases delta hd with rfl | rfl <;>
    simp only [Nat.reduceMod] at hp <;> subst p <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hu <;> subst u <;>
    simp at back values ⊢

#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/12-same_u26_nine_one_nine_upper_four_successor.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS BEGIN 12 same_u26_nine_one_nine_upper_four_successor\n"
  out.flush

theorem same_u26_nine_one_nine_upper_four_successor
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    ((((((((((((((
    (
    (
    (
    (
    (
    (
    (
    (
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    Matched A V 29 3 ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    SixteenExitRows (R U L 30) (Q U L 30)
      (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 18 ∧
       carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    (3 ≤ U 31 ∧ U 31 ≤ 9 ∧ carry P 31 = 0 ∧
     (Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9) ∧
     (Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
        Matched A V 31 (A 31))) ∧
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L))) ∧
    (Q U L 30 = 9 → Q U L 31 = 9 →
      carry (Q U L) 31 = 1 ∧
      nextColumns (Q U L) L 31 = (9 + carry (Q U L) (L - 31)) % 10 ∧
      carry (nextColumns (Q U L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 31 = 1 ∧
      Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧
      (Q U L 32 = 9 →
        carry (Q U L) 32 = 1 ∧
        carry (Q U L) (L - 32) = carry (Q U L) (L - 31) ∧
        nextColumns (Q U L) L 32 = (9 + carry (Q U L) (L - 31)) % 10 ∧
        carry (nextColumns (Q U L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 =
          1 - carry (Q U L) (L - 31)))) ∧
    (Q U L 30 = 18 → EighteenNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
      Matched A V 31 (A 31))) ∧
    (Q U L 30 = 9 → NineNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (Q U L 30 = 9 →
      1 ≤ A 31 ∧ A 31 ≤ 6 ∧ A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 ∧
      A 31 ≤ U 32 ∧ U 32 ≤ A 31 + 9 ∧
      (Matched A V 32 (P 32 - A 31) ∨
       (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
        carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0)) ∧
      ((carry U (L - 32) = 1 ∨ U 31 = 9) →
        Matched A V 32 (P 32 - A 31) ∧ 34 ≤ V ∧ 36 ≤ L))) ∧
    (Q U L 30 = 9 → U 31 = 9 →
      A 31 = 6 ∧ P 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q U L) 32 = 1 ∧
      NineReturnRows (U 32) (T U L 32) (R U L 32) (Q U L 32)
        (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) ∧
      (U 32 = 6 → P 32 = 9 ∧ Matched A V 32 3 ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ Matched A V 32 5 ∧ carry P (W - 32) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      12 ≤ U 33 ∧ U 33 ≤ 14 ∧ U 33 = P 33 + 10 ∧
      carry P 33 = 1 ∧ carry P (W - 33) = 0 ∧
      ((U 33 = 12 ∧ P 33 = 2 ∧ A 33 = 9 ∧
          carry A (V - 32) = 1 ∧ carry A (V - 33) = 0 ∧
          carry A (V - 34) = 0 ∧ carry A 34 = 1) ∨
       (U 33 = 13 ∧ P 33 = 3 ∧ A 33 = 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       (U 33 = 14 ∧ P 33 = 4 ∧ A 33 = 1 + 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      carry (nextColumns (Q U L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q U L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0 ∧
      (Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
        (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17)) ∧
      EighteenFutureRows (U 33) (T U L 33) (R U L 33) (Q U L 33)
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      Q U L 33 ≠ 5 ∧ 35 ≤ V ∧ 37 ≤ L ∧
      (U 33 = 12 → Q U L 33 = 0 ∧ P 33 = 2 ∧ carry P 34 = 0 ∧
        U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9) ∧
      A 34 + 3 = U 34 ∧ P 34 = A 34 + 10 ∧ Matched A V 34 (A 34) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry U 34 = 1 ∧ carry (T U L) 34 = 0 ∧
      carry (R U L) 34 = 1 ∧ carry P (W - 34) = 1 ∧ carry A 35 = 0 ∧ carry P 35 = 1)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (Q U L 34 = 9 ∨ Q U L 34 = 18) ∧ carry (Q U L) 34 = 0 ∧
      nextColumns (Q U L) L 34 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 34 = 9 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (Q U L) L) 34 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
      ZeroFutureReturnRows (U 34) (T U L 34) (R U L 34) (Q U L 34)
        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35)) ∧
      (Q U L 34 = 9 → carry (Q U L) (L - 34) = 0 ∧ carry (Q U L) (L - 35) = 0) ∧
      (Q U L 34 = 18 → carry (Q U L) (L - 34) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      ZeroReturnFrame (Q U L) L 34 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 34 ∧
      (Q U L 34 = 9 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 8)) ∧
      (Q U L 34 = 18 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 9) ∨
        (14 ≤ Q U L 35 ∧ Q U L 35 ≤ 17)) ∧
      (Q U L 35 = 0 → ZeroReturnFrame (Q U L) L 36 ∧
        (Q U L 36 = 9 ∨ Q U L 36 = 18)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      AncestorReturnPorts (U 34) (Q U L 34) (U 35) (P 35) (A 34) ∧
      Matched A V 35 (P 35 - A 34) ∧
      37 ≤ V ∧ 39 ≤ L ∧ carry P 36 = 0 ∧ carry P (W - 35) = 0 ∧
      (Q U L 35 = 0 →
        (Q U L 36 = 9 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 8)) ∧
        (Q U L 36 = 18 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 9) ∨
          (14 ≤ Q U L 37 ∧ Q U L 37 ≤ 17)) ∧
        (Q U L 37 = 0 → ZeroReturnFrame (Q U L) L 38)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 35 ≠ 9 ∧ U 35 ≠ 9 ∧
      (Q U L 34 = 18 → U 35 = 12 ∧ P 35 = 8 ∧ Matched A V 35 5 ∧
        EighteenReturnNextRows (T U L 35) (R U L 35) (Q U L 35)
          (carry U (L - 36)) (carry (T U L) (L - 36)) (carry (R U L) (L - 36))))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 → Q U L 34 = 18 →
      4 ≤ P 36 ∧ P 36 ≤ 15 ∧ 9 ≤ U 36 ∧ U 36 ≤ 18 ∧
      (Q U L 35 = 0 →
        U 36 = 9 ∧ T U L 36 = 9 ∧ R U L 36 = 9 ∧ Q U L 36 = 9 ∧
        P 36 = 10 ∧ Matched A V 36 5 ∧ 38 ≤ V ∧ 40 ≤ L ∧
        carry P 37 = 1 ∧ carry P (W - 36) = 1 ∧
        carry U 37 = 1 ∧ carry (T U L) 37 = 0 ∧ carry (R U L) 37 = 1 ∧
        carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 1 ∧
        carry (R U L) (L - 37) = 0) ∧
      (Q U L 35 = 5 → 14 ≤ U 36))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      U 36 = 18 ∧ T U L 36 = 17 ∧ R U L 36 = 14 ∧ Q U L 36 = 9 ∧
      P 36 = 9 ∧ Matched A V 36 4 ∧ 38 ≤ V ∧ 40 ≤ L ∧
      carry P 37 = 0 ∧ carry P (W - 36) = 1 ∧ carry P (W - 37) = 1 ∧
      carry U 37 = 1 ∧ carry (T U L) 37 = 1 ∧ carry (R U L) 37 = 1 ∧
      carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 0 ∧ carry (R U L) (L - 37) = 0 ∧
      carry (Q U L) 36 = 0 ∧ carry (Q U L) 37 = 0 ∧
      nextColumns (Q U L) L 36 = 14 + carry (Q U L) (L - 36) ∧
      carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 36) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 36) = 1 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 36)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      FiveNextRows (U 37) (T U L 37) (R U L 37) (Q U L 37)
        (carry U (L - 38)) (carry (T U L) (L - 38)) (carry (R U L) (L - 38)) ∧
      (U 37 = 0 ∨ U 37 = 1 ∨ U 37 = 4 ∨ U 37 = 9) ∧
      (P 37 = 9 ∨ P 37 = 10 ∨ P 37 = 11 ∨ P 37 = 14) ∧
      (P 37 ≤ 11 → Matched A V 37 (P 37 - 4)) ∧
      (P 37 = 14 → A 37 = 9 ∧ carry A 38 = 0 ∧
        carry A (V - 36) = 0 ∧ carry A (V - 37) = 1 ∧ carry A (V - 38) = 1) ∧
      39 ≤ V ∧ 41 ≤ L ∧ carry P 38 = P 37 / 10 ∧
      carry (nextColumns (Q U L) L) 37 = 1 ∧
      (Q U L 37 = 9 → carry (Q U L) (L - 37) = 1 ∧
        nextColumns (Q U L) L 37 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1) ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 37)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      (Q U L 37 = 9 →
        (Q U L 38 = 9 ∨ Q U L 38 = 10 ∨ Q U L 38 = 11 ∨
          Q U L 38 = 14 ∨ Q U L 38 = 15 ∨ Q U L 38 = 16) ∧
        carry (nextColumns (Q U L) L) 38 = 1 ∧
        (Q U L 38 = 9 → carry (Q U L) (L - 38) = 1 ∧
          nextColumns (Q U L) L 38 = 9 ∧
          carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 =
            1 - carry (nextColumns (Q U L) L) ((L + 1) - 39) ∧
          (carry (nextColumns (Q U L) L) ((L + 1) - 39) = 1 →
            P196.Research.FutureNineFrame.Frame (Q U L) L 38))) ∧
      (U 37 = 4 →
        P 37 = 14 ∧ U 38 = 4 ∧ T U L 38 = 9 ∧ R U L 38 = 9 ∧ Q U L 38 = 9 ∧
        carry U 38 = 0 ∧ carry (T U L) 38 = 1 ∧ carry (R U L) 38 = 1 ∧
        carry U (L - 39) = 1 ∧ carry (T U L) (L - 39) = 0 ∧
        carry (R U L) (L - 39) = 0 ∧ P 38 = 9 ∧ A 38 = 9 ∧ carry A 39 = 0 ∧
        carry A (V - 38) = 1 ∧ carry A (V - 39) = 1 ∧ carry P 39 = 1 ∧
        carry P (W - 38) = 0 ∧ carry P (W - 39) = 0 ∧ 40 ≤ V ∧ 42 ≤ L ∧
        U 39 = (P 39 + 1) % 10 + 9 ∧ 9 ≤ U 39))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 → U 37 = 4 →
      UpperFourNextRows (U 39) (T U L 39) (R U L 39) (Q U L 39)
        (carry U (L - 40)) (carry (T U L) (L - 40)) (carry (R U L) (L - 40)) ∧
      (U 39 = 9 ∨ U 39 = 10 ∨ U 39 = 11 ∨ U 39 = 12 ∨ U 39 = 14) ∧
      (P 39 = 9 ∨ P 39 = 0 ∨ P 39 = 1 ∨ P 39 = 2 ∨ P 39 = 4) ∧
      carry U 39 = 0 ∧ carry (T U L) 39 = 1 ∧ carry (R U L) 39 = 1 ∧
      (U 39 = 9 → A 39 = 9 ∧ P 39 = 9 ∧ carry A 40 = 0 ∧
        carry A (V - 40) = 1 ∧ carry P 40 = 1 ∧ carry P (W - 40) = 0) ∧
      (U 39 ≠ 9 → A 39 = U 39 ∧ P 39 + 10 = U 39 ∧
        Matched A V 39 (U 39 - 9) ∧ carry P 40 = 0) ∧
      41 ≤ V ∧ 43 ≤ L ∧ carry (nextColumns (Q U L) L) 39 = 1 ∧
      (Q U L 39 = 9 → carry (Q U L) (L - 39) = 1 ∧
        nextColumns (Q U L) L 39 = 9 ∧
        (carry (nextColumns (Q U L) L) ((L + 1) - 40) = 1 →
          P196.Research.FutureNineFrame.Frame (Q U L) L 39))) := by
  have current := same_u26_nine_one_nine_five_upper_four
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418 q355 u374
  obtain ⟨_u3618,_t3617,_r3614,_q369,_p369,_match36,_v38,_l40,_pl370,_ph361,_ph371,
    _ul371,_tl371,_rl371,_uh370,_th370,_rh370,_ql360,ql370,_b36,_bl361,_cl360,_bh361,_ch361,_oldFrame⟩ :=
    current.1.1.2 q30nine u31nine q32eighteen u33twelve q3418 q355
  have rows37 := (current.1.2 q30nine u31nine q32eighteen u33twelve q3418 q355).1
  have q379 := (four_selected_row _ _ _ _ _ _ _ rows37 u374).2.2.1
  obtain ⟨future37,upper37⟩ := current.2 q30nine u31nine q32eighteen u33twelve q3418 q355
  obtain ⟨_p3714,u384,t389,r389,q389,ul380,tl381,rl381,uh391,th390,rh390,
    p389,a389,al390,_ah381,ah391,pl391,_ph380,ph390,v40,l42,emit39,lower39⟩ := upper37 u374
  obtain ⟨_values38,bl381,nine38⟩ := future37 q379
  obtain ⟨qh381,b389,cl38,frame38⟩ := nine38 q389
  clear current future37 upper37 rows37 _oldFrame
  have ql380 : carry (Q U L) 38 = 0 := by rw [row_low (Q U L) 37,q379,ql370]
  have bb39 := row_bit (nextColumns (Q U L) L) (L + 1) ((L + 1) - 39) hB (Nat.sub_le _ _)
  have future39 :
      (Q U L 39 = 9 ∨ Q U L 39 = 10 ∨ Q U L 39 = 11 ∨
        Q U L 39 = 14 ∨ Q U L 39 = 15 ∨ Q U L 39 = 16) ∧
      carry (nextColumns (Q U L) L) 39 = 1 ∧
      (Q U L 39 = 9 → carry (Q U L) (L - 39) = 1 ∧
        nextColumns (Q U L) L 39 = 9 ∧
        (carry (nextColumns (Q U L) L) ((L + 1) - 40) = 1 →
          P196.Research.FutureNineFrame.Frame (Q U L) L 39)) := by
    rcases bit_cases _ bb39 with bzero | bone
    · have cl381 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 1 := by
        simpa only [bzero,Nat.sub_zero] using cl38
      have h := nine_with_next_carry_one_support (Q U L) L 38 hQ hB (by omega)
        hcQ hcB hcC hsmall q389 ql380 qh381 b389 bl381 cl381
      refine ⟨h.1,h.2.1,?_⟩
      intro q399
      obtain ⟨qh391,b399,_ratio,nextFrame⟩ := h.2.2 q399
      exact ⟨qh391,b399,nextFrame⟩
    · have h := frame_next_support_and_nine_preservation (Q U L) L 38 hQ hB
        (by omega) hcQ hcB hcC hsmall (frame38 bone)
      have values : Q U L 39 = 9 ∨ Q U L 39 = 10 ∨ Q U L 39 = 11 ∨
          Q U L 39 = 14 ∨ Q U L 39 = 15 ∨ Q U L 39 = 16 := by
        rcases h.1 with h9 | h14 | h15 | h16 <;> omega
      have bl391 : carry (nextColumns (Q U L) L) 39 = 1 := by
        rw [row_low (nextColumns (Q U L) L) 38,b389,bl381]
      refine ⟨values,bl391,?_⟩
      intro q399
      have frame39 := h.2 q399
      exact ⟨frame39.2.2.1,frame39.2.2.2.1,fun _ => frame39⟩
  have ul390 : carry U 39 = 0 := by rw [row_low U 38,u384,ul380]
  have tl391 : carry (T U L) 39 = 1 := by rw [row_low (T U L) 38,t389,tl381]
  have rl391 : carry (R U L) 39 = 1 := by rw [row_low (R U L) 38,r389,rl381]
  have ub40 := row_bit U L (L - 40) hU (Nat.sub_le _ _)
  have tb40 := row_bit (T U L) L (L - 40) hT (Nat.sub_le _ _)
  have rb40 := row_bit (R U L) L (L - 40) hR (Nat.sub_le _ _)
  have highU : (U 39 + carry U (L - 40)) / 10 = 1 := by
    simpa only [uh391] using (row_high U L 39 hU (by omega)).symm
  have highT : (T U L 39 + carry (T U L) (L - 40)) / 10 = 0 := by
    simpa only [th390] using (row_high (T U L) L 39 hT (by omega)).symm
  have highR : (R U L 39 + carry (R U L) (L - 40)) / 10 = 0 := by
    simpa only [rh390] using (row_high (R U L) L 39 hR (by omega)).symm
  have et : T U L 39 = U 39 % 10 + (U 39 + carry U (L - 40)) % 10 := by
    simpa only [ul390,Nat.add_zero] using row_ng U L 39 hU (by omega) hcU
  have er : R U L 39 = (T U L 39 + 1) % 10 + (T U L 39 + carry (T U L) (L - 40)) % 10 := by
    simpa only [tl391] using row_ng (T U L) L 39 hT (by omega) hcT
  have eq : Q U L 39 = (R U L 39 + 1) % 10 + (R U L 39 + carry (R U L) (L - 40)) % 10 := by
    simpa only [rl391] using row_ng (R U L) L 39 hR (by omega) hcR
  obtain ⟨rows39,valuesU⟩ := upper_four_next_scalar _ _ _ _ _ _ _
    lower39 (hU.2.2.1 39 (by omega)) ub40 tb40 rb40 highU highT highR et er eq future39.1
  have emitA39 : P 39 = A 39 % 10 := by
    have he := row_grow A V 38 hA (by omega) hGrowA
    rw [hAP 39 (by omega),a389,al390,ah391] at he
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he
  have ab40 := row_bit A V (V - 40) hA (Nat.sub_le _ _)
  have highA : 1 = (A 39 + carry A (V - 40)) / 10 := by
    simpa only [ah391] using row_high A V 39 hA (by omega)
  obtain ⟨valuesP,nineA,otherA⟩ := upper_nine_ancestor_scalar _ _ _ _
    (hA.2.2.1 39 (by omega)) ab40 highA emitA39 emit39 valuesU
  have lowA : carry A 40 = A 39 / 10 := by rw [row_low A 39,al390,Nat.add_zero]
  have nine : U 39 = 9 → A 39 = 9 ∧ P 39 = 9 ∧ carry A 40 = 0 ∧
      carry A (V - 40) = 1 ∧ carry P 40 = 1 ∧ carry P (W - 40) = 0 := by
    intro u399
    obtain ⟨a399,p399,aDiv,ah401⟩ := nineA u399
    have pl401 : carry P 40 = 1 := by rw [row_low P 39,p399,pl391]
    have pb40 := row_bit P W (W - 40) hP (Nat.sub_le _ _)
    have ph400 : carry P (W - 40) = 0 := by
      have he := row_high P W 39 hP (by omega)
      rw [ph390,p399,nine_cut_scalar _ pb40] at he
      exact he.symm
    exact ⟨a399,p399,lowA.trans aDiv,ah401,pl401,ph400⟩
  have other : U 39 ≠ 9 → A 39 = U 39 ∧ P 39 + 10 = U 39 ∧
      Matched A V 39 (U 39 - 9) ∧ carry P 40 = 0 := by
    intro unot9
    obtain ⟨aEq,pEq,aDiv,pDiv⟩ := otherA unot9
    have al401 := lowA.trans aDiv
    have matched : Matched A V 39 (U 39 - 9) := by
      constructor
      · rw [aEq,ah391,Nat.mul_one]
        exact (Nat.sub_add_cancel lower39).symm
      · exact al401.trans ah391.symm
    have pl400 : carry P 40 = 0 := by
      calc
        carry P 40 = (P 39 + carry P 39) / 10 := row_low P 39
        _ = 0 := by simpa only [pl391] using pDiv
    exact ⟨aEq,pEq,matched,pl400⟩
  have v41 : 41 ≤ V := by
    by_cases u399 : U 39 = 9
    · have al400 := (nine u399).2.2.1
      by_cases veq : V = 40
      · rw [veq] at hGrowA
        exact False.elim ((by decide : (0 : Nat) ≠ 1) (al400.symm.trans hGrowA))
      · omega
    · have room := matched_terminal_room A V 39 (U 39 - 9) (by omega)
        (Nat.le_of_eq hA0) hGrowA (other u399).2.2.1
      omega
  exact ⟨rows39,valuesU,valuesP,ul390,tl391,rl391,nine,other,v41,by omega,
    future39.2.1,future39.2.2⟩


#eval do
  let out ← IO.FS.Handle.mk "/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001/markers/13-DECLARATIONS_COMPLETE.txt" .write
  out.putStr "P196_UPPER_FOUR_SUCCESSOR_FILE_PROGRESS DECLARATIONS_COMPLETE 12\n"
  out.flush

#print axioms same_u26_nine_one_nine_upper_four_successor
end P196.Research.NormalSixteenUpperFourSuccessor
