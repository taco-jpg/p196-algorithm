import P196.Foundations.LychrelDigitSums

/-!
Two complete physical j=6 controls of width 32, for markers 4 and 7.
Each has a positive 11-divisible decimal realization with nonzero units,
two growths, three nongrowths, a globally low fifth image, and its first
ordinary palindrome at step six. No reachability from 196 is asserted.
Finite checks use ordinary kernel-reduced decidability.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNonemptyCollarControls
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private def word (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

private def marker (a : Fin 2) : Nat :=
  match a.val with
  | 0 => 4
  | 1 => 7
  | _ => 0

private def number (a : Fin 2) : Nat :=
  match a.val with
  | 0 => 89899945277777770000000000000201
  | 1 => 89799970000000000000000000000301
  | _ => 0

private def digits (a : Fin 2) : Nat → Nat :=
  word <| match a.val with
  | 0 => [1,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,7,7,7,7,7,7,7,2,5,4,9,9,9,8,9,8]
  | 1 => [1,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,9,9,7,9,8]
  | _ => []

private def rows (a : Fin 2) : List (List Nat) :=
  match a.val with
  | 0 =>
    [[9,9,10,9,9,9,4,5,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,2,5,4,9,9,9,10,9,9],
     [10,9,0,0,9,9,14,9,7,9,14,14,14,14,14,14,14,14,14,14,14,14,14,9,7,9,14,9,9,0,0,9,10],
     [1,0,10,0,10,9,4,4,17,17,4,10,10,10,10,10,10,10,10,10,10,10,10,4,17,17,4,4,9,10,0,10,0,1],
     [2,1,0,2,0,9,9,9,15,15,10,1,2,2,2,2,2,2,2,2,2,2,1,10,15,15,9,9,9,0,2,0,1,2],
     [4,2,0,4,1,9,9,9,11,12,1,3,4,4,4,4,4,4,4,4,4,4,3,1,12,11,9,9,9,1,4,0,2,4],
     [8,4,0,8,3,9,9,9,3,5,3,6,8,8,8,8,8,8,8,8,8,8,6,3,5,3,9,9,9,3,8,0,4,8]]
  | 1 =>
    [[9,9,10,9,9,9,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,9,9,10,9,9],
     [10,9,0,0,9,9,17,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,17,9,9,0,0,9,10],
     [1,0,10,0,10,9,7,15,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,15,7,9,10,0,10,0,1],
     [2,1,0,2,0,9,16,10,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,10,16,9,0,2,0,1,2],
     [4,2,0,4,1,9,13,2,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,11,2,13,9,1,4,0,2,4],
     [8,4,0,8,3,9,6,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,6,6,9,3,8,0,4,8]]
  | _ => []

private def stage (a : Fin 2) (t : Nat) : Nat → Nat :=
  word ((rows a).getD t [])

private def width (t : Nat) : Nat :=
  if t = 0 then 32 else if t = 1 then 33 else 34

private def finalCarry (t : Nat) : Nat := if t < 2 then 1 else 0

private theorem checked_initial :
    ∀ a : Fin 2,
      0 < number a ∧ number a % 11 = 0 ∧ 0 < digits a 0 ∧
      0 < digits a 31 ∧ value (digits a) 32 = number a ∧
      (∀ i : Fin 32, digits a i.val ≤ 9 ∧
        columnSum (digits a) 32 i.val = stage a 0 i.val) ∧
      stage a 0 0 = 9 ∧ stage a 0 1 = 9 ∧ stage a 0 2 = 10 ∧
      stage a 0 3 = 9 ∧ stage a 0 4 = 9 ∧ stage a 0 5 = 9 ∧
      stage a 0 6 = marker a := by
  decide

private theorem checked_transitions :
    ∀ a : Fin 2, ∀ t : Fin 5,
      carry (stage a t.val) (width t.val) = finalCarry t.val ∧
      nextWidth (stage a t.val) (width t.val) = width (t.val+1) ∧
      ∀ i : Fin (width (t.val+1)),
        nextColumns (stage a t.val) (width t.val) i.val =
          stage a (t.val+1) i.val := by
  decide

private theorem checked_last :
    ∀ a : Fin 2, ∀ i : Fin 34, stage a 5 i.val ≤ 9 := by
  decide

private theorem checked_no_earlier :
    ∀ a : Fin 2, ∀ t : Fin 6, ¬ Palindrome (orbit (number a) t.val) := by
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

private theorem iter_matches (a : Fin 2) (t : Nat) (ht : t ≤ 5) :
    (iterPairs (stage a 0) 32 t).1 = width t ∧
      ∀ i, i < width t → (iterPairs (stage a 0) 32 t).2 i = stage a t i := by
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
        (iterPairs (stage a 0) 32 t).2 (stage a t) (stage a (t+1))
        he hw (fun i hi => hs ⟨i, hi⟩)
      change
        nextWidth (iterPairs (stage a 0) 32 t).2 (iterPairs (stage a 0) 32 t).1 =
          width (t+1) ∧
        ∀ i, i < width (t+1) →
          nextColumns (iterPairs (stage a 0) 32 t).2
            (iterPairs (stage a 0) 32 t).1 i = stage a (t+1) i
      simpa only [hW] using hn

/-- Both allowed nonempty-collar markers have complete width-32 numeric
controls. The first low marker is at index six, and all six ordinary
successors belong to the same positive 11-divisible initial number. -/
theorem four_and_seven_have_nonempty_physical_controls
    (x : Nat) (hx : x = 4 ∨ x = 7) :
    ∃ (n : Nat) (d q : Nat → Nat),
      0 < n ∧ n % 11 = 0 ∧ 0 < d 0 ∧ Canonical n d 32 ∧
      Admissible 32 q ∧ (∀ i, i < 32 → columnSum d 32 i = q i) ∧
      q 0 = 9 ∧ q 1 = 9 ∧ q 2 = 10 ∧ q 3 = 9 ∧ q 4 = 9 ∧
      q 5 = 9 ∧ q 6 = x ∧
      (∀ t, t ≤ 5 →
        (iterPairs q 32 t).1 = if t = 0 then 32 else if t = 1 then 33 else 34) ∧
      (∀ t, t < 5 →
        carry (iterPairs q 32 t).2 (iterPairs q 32 t).1 =
          if t < 2 then 1 else 0) ∧
      (∀ i, i < (iterPairs q 32 5).1 → (iterPairs q 32 5).2 i ≤ 9) ∧
      (∀ t, t < 6 → ¬ Palindrome (orbit n t)) ∧
      Palindrome (orbit n 6) := by
  have hex : ∃ a : Fin 2, marker a = x := by
    rcases hx with hx | hx
    · exact ⟨0, by simpa [marker] using hx.symm⟩
    · exact ⟨1, by simpa [marker] using hx.symm⟩
  obtain ⟨a, hax⟩ := hex
  obtain ⟨hn, hmod, hunit, hlead, hvalue, hd,
    h0, h1, h2, h3, h4, h5, h6⟩ := checked_initial a
  have hcan : Canonical (number a) (digits a) 32 :=
    ⟨by decide, (fun i hi => (hd ⟨i, hi⟩).1), hlead, hvalue⟩
  have hrep : ∀ i, i < 32 → columnSum (digits a) 32 i = stage a 0 i :=
    fun i hi => (hd ⟨i, hi⟩).2
  have ha : Admissible 32 (stage a 0) :=
    NormalizationBridge.admissible_congr 32 (columnSum (digits a) 32) (stage a 0)
      (NormalizationBridge.canonical_admissible (number a) (digits a) 32 hcan) hrep
  have hwidth : ∀ t, t ≤ 5 → (iterPairs (stage a 0) 32 t).1 = width t :=
    fun t ht => (iter_matches a t ht).1
  have hcarry : ∀ t, t < 5 →
      carry (iterPairs (stage a 0) 32 t).2 (iterPairs (stage a 0) 32 t).1 =
        finalCarry t := by
    intro t ht
    obtain ⟨hW, he⟩ := iter_matches a t (by omega)
    rw [hW]
    exact (carry_congr_upto _ _ (width t) he (width t) (Nat.le_refl _)).trans
      (checked_transitions a ⟨t, ht⟩).1
  have hlow : ∀ i, i < (iterPairs (stage a 0) 32 5).1 →
      (iterPairs (stage a 0) 32 5).2 i ≤ 9 := by
    intro i hi
    obtain ⟨hW, he⟩ := iter_matches a 5 (by decide)
    have hi34 : i < 34 := by simpa [hW, width] using hi
    rw [he i (by simpa [width] using hi34)]
    exact checked_last a ⟨i, hi34⟩
  have hfirst : ∀ t, t < 6 → ¬ Palindrome (orbit (number a) t) :=
    fun t ht => checked_no_earlier a ⟨t, ht⟩
  have hp : Palindrome (orbit (number a) 6) :=
    iterPairs_low_palindrome (number a) (digits a) (stage a 0) 32 5 hcan hrep hlow
  exact ⟨number a, digits a, stage a 0, hn, hmod, hunit, hcan, ha, hrep,
    h0, h1, h2, h3, h4, h5, h6.trans hax, hwidth, hcarry, hlow, hfirst, hp⟩

#print axioms four_and_seven_have_nonempty_physical_controls
end P196.Actual196NongrowthAdjacency.ZeroGapNonemptyCollarControls
