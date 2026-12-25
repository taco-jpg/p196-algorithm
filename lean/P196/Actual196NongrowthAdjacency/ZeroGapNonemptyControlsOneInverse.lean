import P196.Foundations.LychrelDigitSums

/-!
One complete nongrowing inverse for each of the two exact width-32 paired
words in source blob 0a7f3781fce0f0c0c12c2c2706ff04bf2acaad71.
The target words are fixed below in full. Each inverse has a positive
11-divisible canonical realization with nonzero units, and its same
ordinary orbit first reaches a palindrome at step seven.
Only these two fixed targets are treated; no further inverse layer is claimed.
All finite certificates use ordinary kernel-reduced decidability.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The two full paired-column targets from the fixed j=6 controls. -/
def fixedControlColumns (x : Nat) : List Nat :=
  match x with
  | 4 => [9,9,10,9,9,9,4,5,2,7,7,7,7,7,7,7,7,7,7,7,7,7,7,2,5,4,9,9,9,10,9,9]
  | 7 => [9,9,10,9,9,9,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,9,9,10,9,9]
  | _ => []

def fixedControl (x i : Nat) : Nat := (fixedControlColumns x).getD i 0

private def word (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

private def marker (a : Fin 2) : Nat :=
  match a.val with
  | 0 => 4
  | 1 => 7
  | _ => 0

private def number (a : Fin 2) : Nat :=
  match a.val with
  | 0 => 34944999099339930440044032500651
  | 1 => 34999930000000000000000000000651
  | _ => 0

private def digits (a : Fin 2) : Nat → Nat :=
  word <| match a.val with
  | 0 => [1,5,6,0,0,5,2,3,0,4,4,0,0,4,4,0,3,9,9,3,3,9,9,0,9,9,9,4,4,9,4,3]
  | 1 => [1,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,9,9,9,9,4,3]
  | _ => []

private def rows (a : Fin 2) : List (List Nat) :=
  match a.val with
  | 0 =>
    [[4,9,15,4,4,14,11,12,0,13,13,3,3,13,13,3,3,13,13,3,3,13,13,0,12,11,14,4,4,15,9,4],
     fixedControlColumns 4,
     [10,9,0,0,9,9,14,9,7,9,14,14,14,14,14,14,14,14,14,14,14,14,14,9,7,9,14,9,9,0,0,9,10],
     [1,0,10,0,10,9,4,4,17,17,4,10,10,10,10,10,10,10,10,10,10,10,10,4,17,17,4,4,9,10,0,10,0,1],
     [2,1,0,2,0,9,9,9,15,15,10,1,2,2,2,2,2,2,2,2,2,2,1,10,15,15,9,9,9,0,2,0,1,2],
     [4,2,0,4,1,9,9,9,11,12,1,3,4,4,4,4,4,4,4,4,4,4,3,1,12,11,9,9,9,1,4,0,2,4],
     [8,4,0,8,3,9,9,9,3,5,3,6,8,8,8,8,8,8,8,8,8,8,6,3,5,3,9,9,9,3,8,0,4,8]]
  | 1 =>
    [[4,9,15,9,9,9,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,9,9,9,15,9,4],
     fixedControlColumns 7,
     [10,9,0,0,9,9,17,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,17,9,9,0,0,9,10],
     [1,0,10,0,10,9,7,15,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,15,7,9,10,0,10,0,1],
     [2,1,0,2,0,9,16,10,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,10,16,9,0,2,0,1,2],
     [4,2,0,4,1,9,13,2,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,11,2,13,9,1,4,0,2,4],
     [8,4,0,8,3,9,6,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,6,6,9,3,8,0,4,8]]
  | _ => []

private def stage (a : Fin 2) (t : Nat) : Nat → Nat :=
  word ((rows a).getD t [])

private def width (t : Nat) : Nat :=
  if t ≤ 1 then 32 else if t = 2 then 33 else 34

private def finalCarry (t : Nat) : Nat := if t = 1 ∨ t = 2 then 1 else 0

private theorem checked_initial :
    ∀ a : Fin 2,
      0 < number a ∧ number a % 11 = 0 ∧ 0 < digits a 0 ∧
      0 < digits a 31 ∧ value (digits a) 32 = number a ∧
      ∀ i : Fin 32, digits a i.val ≤ 9 ∧
        columnSum (digits a) 32 i.val = stage a 0 i.val ∧
        stage a 1 i.val = fixedControl (marker a) i.val := by
  decide

private theorem checked_transitions :
    ∀ a : Fin 2, ∀ t : Fin 6,
      carry (stage a t.val) (width t.val) = finalCarry t.val ∧
      nextWidth (stage a t.val) (width t.val) = width (t.val+1) ∧
      ∀ i : Fin (width (t.val+1)),
        nextColumns (stage a t.val) (width t.val) i.val =
          stage a (t.val+1) i.val := by
  decide

private theorem checked_last :
    ∀ a : Fin 2, ∀ i : Fin 34, stage a 6 i.val ≤ 9 := by
  decide

private theorem checked_no_earlier :
    ∀ a : Fin 2, ∀ t : Fin 7, ¬ Palindrome (orbit (number a) t.val) := by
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

private theorem iter_matches (a : Fin 2) (t : Nat) (ht : t ≤ 6) :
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


/-- Each of the two specified complete targets has one positive,
11-divisible, same-width nongrowing predecessor. Its same ordinary
numeric history first reaches a palindrome at step seven. -/
theorem fixed_controls_have_one_nongrowth_inverse
    (x : Nat) (hx : x = 4 ∨ x = 7) :
    ∃ (n : Nat) (d p : Nat → Nat),
      0 < n ∧ n % 11 = 0 ∧ 0 < d 0 ∧ Canonical n d 32 ∧
      Admissible 32 p ∧ (∀ i, i < 32 → columnSum d 32 i = p i) ∧
      carry p 32 = 0 ∧ nextWidth p 32 = 32 ∧
      (∀ i, i < 32 → nextColumns p 32 i = fixedControl x i) ∧
      (∀ t, t ≤ 6 →
        (iterPairs p 32 t).1 = if t ≤ 1 then 32 else if t = 2 then 33 else 34) ∧
      (∀ t, t < 6 →
        carry (iterPairs p 32 t).2 (iterPairs p 32 t).1 =
          if t = 1 ∨ t = 2 then 1 else 0) ∧
      (∀ i, i < (iterPairs p 32 6).1 → (iterPairs p 32 6).2 i ≤ 9) ∧
      (∀ t, t < 7 → ¬ Palindrome (orbit n t)) ∧
      Palindrome (orbit n 7) := by
  have hex : ∃ a : Fin 2, marker a = x := by
    rcases hx with hx | hx
    · exact ⟨0, by simpa [marker] using hx.symm⟩
    · exact ⟨1, by simpa [marker] using hx.symm⟩
  obtain ⟨a, hax⟩ := hex
  obtain ⟨hn, hmod, hunit, hlead, hvalue, hd⟩ := checked_initial a
  have hcan : Canonical (number a) (digits a) 32 :=
    ⟨by decide, (fun i hi => (hd ⟨i, hi⟩).1), hlead, hvalue⟩
  have hrep : ∀ i, i < 32 → columnSum (digits a) 32 i = stage a 0 i :=
    fun i hi => (hd ⟨i, hi⟩).2.1
  have ha : Admissible 32 (stage a 0) :=
    NormalizationBridge.admissible_congr 32 (columnSum (digits a) 32) (stage a 0)
      (NormalizationBridge.canonical_admissible (number a) (digits a) 32 hcan) hrep
  have hc0 := (checked_transitions a (0 : Fin 6)).1
  change carry (stage a 0) 32 = 0 at hc0
  have hw0 := (checked_transitions a (0 : Fin 6)).2.1
  change nextWidth (stage a 0) 32 = 32 at hw0
  have htarget : ∀ i, i < 32 →
      nextColumns (stage a 0) 32 i = fixedControl x i := by
    intro i hi
    have hi' : i < width (0+1) := by simpa [width] using hi
    have hs := (checked_transitions a (0 : Fin 6)).2.2 ⟨i, hi'⟩
    change nextColumns (stage a 0) 32 i = stage a 1 i at hs
    exact hs.trans (by simpa only [hax] using (hd ⟨i, hi⟩).2.2)
  have hwidth : ∀ t, t ≤ 6 → (iterPairs (stage a 0) 32 t).1 = width t :=
    fun t ht => (iter_matches a t ht).1
  have hcarry : ∀ t, t < 6 →
      carry (iterPairs (stage a 0) 32 t).2 (iterPairs (stage a 0) 32 t).1 =
        finalCarry t := by
    intro t ht
    obtain ⟨hW, he⟩ := iter_matches a t (by omega)
    rw [hW]
    exact (carry_congr_upto _ _ (width t) he (width t) (Nat.le_refl _)).trans
      (checked_transitions a ⟨t, ht⟩).1
  have hlow : ∀ i, i < (iterPairs (stage a 0) 32 6).1 →
      (iterPairs (stage a 0) 32 6).2 i ≤ 9 := by
    intro i hi
    obtain ⟨hW, he⟩ := iter_matches a 6 (by decide)
    have hi34 : i < 34 := by simpa [hW, width] using hi
    rw [he i (by simpa [width] using hi34)]
    exact checked_last a ⟨i, hi34⟩
  have hfirst : ∀ t, t < 7 → ¬ Palindrome (orbit (number a) t) :=
    fun t ht => checked_no_earlier a ⟨t, ht⟩
  have hp : Palindrome (orbit (number a) 7) :=
    iterPairs_low_palindrome (number a) (digits a) (stage a 0) 32 6 hcan hrep hlow
  exact ⟨number a, digits a, stage a 0, hn, hmod, hunit, hcan, ha, hrep,
    hc0, hw0, htarget, hwidth, hcarry, hlow, hfirst, hp⟩

#print axioms fixed_controls_have_one_nongrowth_inverse
end P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse
