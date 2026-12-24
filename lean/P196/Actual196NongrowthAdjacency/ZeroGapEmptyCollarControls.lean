import P196.Foundations.LychrelDigitSums

/-!
Six complete physical j=5 controls of width 30. Each has a positive
11-divisible decimal realization, two growths, three nongrowths, and a
globally low fifth image. No reachability from 196 is asserted.
Finite checks use ordinary kernel-reduced decidability.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarControls
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private def word (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

private def marker (a : Fin 6) : Nat :=
  match a.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 5
  | 5 => 7
  | _ => 0

private def number (a : Fin 6) : Nat :=
  match a.val with
  | 0 => 819990000000000000000000000181
  | 1 => 879991618888888000000000000121
  | 2 => 899992007777777000000000000101
  | 3 => 849994054444444000000000000151
  | 4 => 869995103333333000000000000131
  | 5 => 839997000000000000000000000161
  | _ => 0

private def digits (a : Fin 6) : Nat → Nat :=
  word <| match a.val with
  | 0 => [1,8,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,9,9,1,8]
  | 1 => [1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,8,8,8,8,8,8,8,1,6,1,9,9,9,7,8]
  | 2 => [1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,7,7,7,7,7,7,7,0,0,2,9,9,9,9,8]
  | 3 => [1,5,1,0,0,0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,4,4,5,0,4,9,9,9,4,8]
  | 4 => [1,3,1,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,0,1,5,9,9,9,6,8]
  | 5 => [1,6,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,9,9,3,8]
  | _ => []

private def rows (a : Fin 6) : List (List Nat) :=
  match a.val with
  | 0 =>
    [[9,9,10,9,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,9,10,9,9],
     [10,9,0,0,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,9,0,0,9,10],
     [1,0,10,0,10,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,10,0,10,0,1],
     [2,1,0,2,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,0,2,0,1,2],
     [4,2,0,4,0,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,0,4,0,2,4],
     [8,4,0,8,0,4,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,4,0,8,0,4,8]]
  | 1 =>
    [[9,9,10,9,9,1,6,1,8,8,8,8,8,8,8,8,8,8,8,8,8,8,1,6,1,9,9,10,9,9],
     [10,9,0,0,9,11,7,7,9,16,16,16,16,16,16,16,16,16,16,16,16,16,9,7,7,11,9,0,0,9,10],
     [1,0,10,0,10,1,9,14,17,6,14,14,14,14,14,14,14,14,14,14,14,14,6,17,14,9,1,10,0,10,0,1],
     [2,1,0,2,0,4,9,9,15,14,9,10,10,10,10,10,10,10,10,10,10,9,14,15,9,9,4,0,2,0,1,2],
     [4,2,0,4,0,9,9,9,11,10,0,2,2,2,2,2,2,2,2,2,2,0,10,11,9,9,9,0,4,0,2,4],
     [8,4,0,8,1,9,9,9,3,1,1,4,4,4,4,4,4,4,4,4,4,1,1,3,9,9,9,1,8,0,4,8]]
  | 2 =>
    [[9,9,10,9,9,2,0,0,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0,0,2,9,9,10,9,9],
     [10,9,0,0,9,12,2,0,7,14,14,14,14,14,14,14,14,14,14,14,14,14,7,0,2,12,9,0,0,9,10],
     [1,0,10,0,10,2,5,2,7,12,10,10,10,10,10,10,10,10,10,10,10,10,12,7,2,5,2,10,0,10,0,1],
     [2,1,0,2,0,5,10,4,15,5,2,2,2,2,2,2,2,2,2,2,2,2,5,15,4,10,5,0,2,0,1,2],
     [4,2,0,4,0,11,0,10,10,11,4,4,4,4,4,4,4,4,4,4,4,4,11,10,10,0,11,0,4,0,2,4],
     [8,4,0,8,1,2,2,1,2,3,9,8,8,8,8,8,8,8,8,8,8,9,3,2,1,2,2,1,8,0,4,8]]
  | 3 =>
    [[9,9,10,9,9,4,0,5,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,0,4,9,9,10,9,9],
     [10,9,0,0,9,14,4,5,9,8,8,8,8,8,8,8,8,8,8,8,8,8,9,5,4,14,9,0,0,9,10],
     [1,0,10,0,10,4,9,9,14,17,16,16,16,16,16,16,16,16,16,16,16,16,17,14,9,9,4,10,0,10,0,1],
     [2,1,0,2,0,10,9,9,9,16,14,14,14,14,14,14,14,14,14,14,14,14,16,9,9,9,10,0,2,0,1,2],
     [4,2,0,4,1,1,0,0,0,14,10,10,10,10,10,10,10,10,10,10,10,10,14,0,0,0,1,1,4,0,2,4],
     [8,4,0,8,2,2,0,0,1,9,2,2,2,2,2,2,2,2,2,2,2,2,9,1,0,0,2,2,8,0,4,8]]
  | 4 =>
    [[9,9,10,9,9,5,1,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,1,5,9,9,10,9,9],
     [10,9,0,0,9,15,6,1,3,6,6,6,6,6,6,6,6,6,6,6,6,6,3,1,6,15,9,0,0,9,10],
     [1,0,10,0,10,5,12,7,4,9,12,12,12,12,12,12,12,12,12,12,12,12,9,4,7,12,5,10,0,10,0,1],
     [2,1,0,2,0,12,4,15,9,9,5,6,6,6,6,6,6,6,6,6,6,5,9,9,15,4,12,0,2,0,1,2],
     [4,2,0,4,1,4,10,10,9,9,11,12,12,12,12,12,12,12,12,12,12,11,9,9,10,10,4,1,4,0,2,4],
     [8,4,0,8,2,9,1,2,0,0,4,6,6,6,6,6,6,6,6,6,6,4,0,0,2,1,9,2,8,0,4,8]]
  | 5 =>
    [[9,9,10,9,9,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,9,10,9,9],
     [10,9,0,0,9,17,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,17,9,0,0,9,10],
     [1,0,10,0,10,7,15,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,15,7,10,0,10,0,1],
     [2,1,0,2,0,16,10,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,10,16,0,2,0,1,2],
     [4,2,0,4,1,13,2,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,11,2,13,1,4,0,2,4],
     [8,4,0,8,3,6,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,6,6,3,8,0,4,8]]
  | _ => []

private def stage (a : Fin 6) (t : Nat) : Nat → Nat :=
  word ((rows a).getD t [])

private def width (t : Nat) : Nat :=
  if t = 0 then 30 else if t = 1 then 31 else 32

private def finalCarry (t : Nat) : Nat := if t < 2 then 1 else 0

private theorem checked_initial :
    ∀ a : Fin 6,
      0 < number a ∧ number a % 11 = 0 ∧ 0 < digits a 0 ∧
      0 < digits a 29 ∧ value (digits a) 30 = number a ∧
      (∀ i : Fin 30, digits a i.val ≤ 9 ∧
        columnSum (digits a) 30 i.val = stage a 0 i.val) ∧
      stage a 0 0 = 9 ∧ stage a 0 1 = 9 ∧ stage a 0 2 = 10 ∧
      stage a 0 3 = 9 ∧ stage a 0 4 = 9 ∧ stage a 0 5 = marker a := by
  decide

private theorem checked_transitions :
    ∀ a : Fin 6, ∀ t : Fin 5,
      carry (stage a t.val) (width t.val) = finalCarry t.val ∧
      nextWidth (stage a t.val) (width t.val) = width (t.val+1) ∧
      ∀ i : Fin (width (t.val+1)),
        nextColumns (stage a t.val) (width t.val) i.val =
          stage a (t.val+1) i.val := by
  decide

private theorem checked_last :
    ∀ a : Fin 6, ∀ i : Fin 32, stage a 5 i.val ≤ 9 := by
  decide

/-- Transport checked finite transitions through existing congruence APIs. -/
private theorem advance_agreement
    (L W : Nat) (r q q' : Nat → Nat)
    (hr : ∀ i, i < L → r i = q i)
    (hw : nextWidth q L = W)
    (hs : ∀ i, i < W → nextColumns q L i = q' i) :
    nextWidth r L = W ∧
      ∀ i, i < W → nextColumns r L i = q' i := by
  have hc := carry_congr_upto r q L hr L (Nat.le_refl L)
  have hwr : nextWidth r L = nextWidth q L := by
    simp only [nextWidth, hc]
  refine ⟨hwr.trans hw, ?_⟩
  intro i hi
  rw [← hs i hi]
  unfold nextColumns
  rw [hc]
  by_cases hz : carry q L = 0
  · have hWL : W = L := by
      simpa only [nextWidth, hz, if_true] using hw.symm
    have hiL : i < L := by omega
    have hjL : L-1-i < L := by omega
    simp only [hz, if_true, columnSum, reflected,
      output_congr_upto r q L hr i hiL,
      output_congr_upto r q L hr (L-1-i) hjL]
  · simp only [hz, if_false, columnSum, reflected,
      extended_congr_upto r q L hr]

private theorem iter_matches (a : Fin 6) (t : Nat) (ht : t ≤ 5) :
    (iterPairs (stage a 0) 30 t).1 = width t ∧
      ∀ i, i < width t → (iterPairs (stage a 0) 30 t).2 i = stage a t i := by
  revert ht
  induction t with
  | zero =>
      intro ht
      constructor
      · rfl
      · intro i hi
        rfl
  | succ t ih =>
      intro ht
      obtain ⟨hW, he⟩ := ih (by omega)
      obtain ⟨hc, hw, hs⟩ := checked_transitions a ⟨t, by omega⟩
      have hn := advance_agreement (width t) (width (t+1))
        (iterPairs (stage a 0) 30 t).2 (stage a t) (stage a (t+1))
        he hw (fun i hi => hs ⟨i, hi⟩)
      change
        nextWidth (iterPairs (stage a 0) 30 t).2 (iterPairs (stage a 0) 30 t).1 =
          width (t+1) ∧
        ∀ i, i < width (t+1) →
          nextColumns (iterPairs (stage a 0) 30 t).2
            (iterPairs (stage a 0) 30 t).1 i = stage a (t+1) i
      simpa only [hW] using hn

/-- Every listed marker has a full width-30 physical control with the
specified actual growth history and a low fifth folded image. -/
theorem six_markers_have_physical_controls
    (x : Nat) (hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7) :
    ∃ (n : Nat) (d q : Nat → Nat),
      0 < n ∧ n % 11 = 0 ∧ 0 < d 0 ∧ Canonical n d 30 ∧
      Admissible 30 q ∧ (∀ i, i < 30 → columnSum d 30 i = q i) ∧
      q 0 = 9 ∧ q 1 = 9 ∧ q 2 = 10 ∧ q 3 = 9 ∧ q 4 = 9 ∧ q 5 = x ∧
      (∀ t, t ≤ 5 →
        (iterPairs q 30 t).1 = if t = 0 then 30 else if t = 1 then 31 else 32) ∧
      (∀ t, t < 5 →
        carry (iterPairs q 30 t).2 (iterPairs q 30 t).1 =
          if t < 2 then 1 else 0) ∧
      (∀ i, i < (iterPairs q 30 5).1 → (iterPairs q 30 5).2 i ≤ 9) ∧
      Palindrome (orbit n 6) := by
  have hex : ∃ a : Fin 6, marker a = x := by
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact ⟨0, by simpa [marker] using hx.symm⟩
    · exact ⟨1, by simpa [marker] using hx.symm⟩
    · exact ⟨2, by simpa [marker] using hx.symm⟩
    · exact ⟨3, by simpa [marker] using hx.symm⟩
    · exact ⟨4, by simpa [marker] using hx.symm⟩
    · exact ⟨5, by simpa [marker] using hx.symm⟩
  obtain ⟨a, hax⟩ := hex
  obtain ⟨hn, hmod, hunit, hlead, hvalue, hd,
    h0, h1, h2, h3, h4, h5⟩ := checked_initial a
  have hcan : Canonical (number a) (digits a) 30 :=
    ⟨by decide, (fun i hi => (hd ⟨i, hi⟩).1), hlead, hvalue⟩
  have hrep : ∀ i, i < 30 → columnSum (digits a) 30 i = stage a 0 i :=
    fun i hi => (hd ⟨i, hi⟩).2
  have ha : Admissible 30 (stage a 0) :=
    NormalizationBridge.admissible_congr 30 (columnSum (digits a) 30) (stage a 0)
      (NormalizationBridge.canonical_admissible (number a) (digits a) 30 hcan) hrep
  have hwidth : ∀ t, t ≤ 5 → (iterPairs (stage a 0) 30 t).1 = width t :=
    fun t ht => (iter_matches a t ht).1
  have hcarry : ∀ t, t < 5 →
      carry (iterPairs (stage a 0) 30 t).2 (iterPairs (stage a 0) 30 t).1 =
        finalCarry t := by
    intro t ht
    obtain ⟨hW, he⟩ := iter_matches a t (by omega)
    rw [hW]
    exact (carry_congr_upto _ _ (width t) he (width t) (Nat.le_refl _)).trans
      (checked_transitions a ⟨t, ht⟩).1
  have hlow : ∀ i, i < (iterPairs (stage a 0) 30 5).1 →
      (iterPairs (stage a 0) 30 5).2 i ≤ 9 := by
    intro i hi
    obtain ⟨hW, he⟩ := iter_matches a 5 (by decide)
    have hi32 : i < 32 := by simpa [hW, width] using hi
    rw [he i (by simpa [width] using hi32)]
    exact checked_last a ⟨i, hi32⟩
  have hp : Palindrome (orbit (number a) 6) :=
    iterPairs_low_palindrome (number a) (digits a) (stage a 0) 30 5 hcan hrep hlow
  exact ⟨number a, digits a, stage a 0, hn, hmod, hunit, hcan, ha, hrep,
    h0, h1, h2, h3, h4, h5.trans hax, hwidth, hcarry, hlow, hp⟩

#print axioms six_markers_have_physical_controls
end P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarControls
