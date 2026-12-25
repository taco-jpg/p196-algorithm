import P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse

/-!
Two complete nongrowth ancestors of the exact paired controls 4 and 7.
The new numeric seeds are fixed explicitly. Their second paired profiles
are the imported fixedControl words; no equality with the old literal
OneInverse numeric seeds is claimed. Only the two prefix column updates
are checked here. The established forward tail and first-hit exclusion
are reused from the imported one-inverse certificate.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsTwoInverses

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse
  (fixedControl fixed_controls_have_one_nongrowth_inverse)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The complete same-seed ordinary traces, through the first palindrome. -/
def twoInverseValues (x : Nat) : List Nat :=
  match x with
  | 4 => [14999995966996665002200106722801,
      25822756067216721672167066722742,
      50545522143344334433443132445594,
      100099945277777777777777255000099,
      1090100498055555555555549804990100,
      1101094587511111111111058745001001,
      2102100066012222222222216599902012,
      4204200022134444444444323199914024,
      8408399935368888888888635399938048]
  | 7 => [14999610000000000000000000305801,
      25849910000000000000000002005742,
      50599930000000000000000004000594,
      100099970000000000000000008000099,
      1090100770000000000000000087990100,
      1101098570000000000000000858001001,
      2102107150000000000000001616902012,
      4204203311000000000000002133914024,
      8408396623000000000000003266938048]
  | _ => []

def twoInverseValue (x t : Nat) : Nat := (twoInverseValues x).getD t 0

private def word (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

private def marker (a : Fin 2) : Nat := if a.val = 0 then 4 else 7

private def number (a : Fin 2) : Nat := twoInverseValue (marker a) 0

private def digits (a : Fin 2) : Nat → Nat :=
  word <| match a.val with
  | 0 => [1,0,8,2,2,7,6,0,1,0,0,2,2,0,0,5,6,6,6,9,9,6,6,9,5,9,9,9,9,9,4,1]
  | 1 => [1,0,8,5,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,6,9,9,9,4,1]
  | _ => []

private def prefixColumns (a : Fin 2) (t : Nat) : List Nat :=
  match a.val, t with
  | 0, 0 => [2,4,17,11,11,16,15,5,10,6,6,11,11,6,6,11,11,6,6,11,11,6,6,10,5,15,16,11,11,17,4,2]
  | 0, 1 => [4,9,15,4,4,14,11,12,0,13,13,3,3,13,13,3,3,13,13,3,3,13,13,0,12,11,14,4,4,15,9,4]
  | 1, 0 => [2,4,17,14,9,9,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,9,9,14,17,4,2]
  | 1, 1 => [4,9,15,9,9,9,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,9,9,9,15,9,4]
  | _, _ => []

private def stage (a : Fin 2) (t : Nat) (i : Nat) : Nat :=
  if t < 2 then word (prefixColumns a t) i else fixedControl (marker a) i

private def width (t : Nat) : Nat :=
  if t ≤ 2 then 32 else if t = 3 then 33 else 34

private def finalCarry (t : Nat) : Nat := if t = 2 ∨ t = 3 then 1 else 0

private theorem checked_initial :
    ∀ a : Fin 2,
      0 < number a ∧ number a % 11 = 0 ∧ 0 < digits a 0 ∧
      0 < digits a 31 ∧ value (digits a) 32 = number a ∧
      ∀ i : Fin 32, digits a i.val ≤ 9 ∧
        columnSum (digits a) 32 i.val = stage a 0 i.val := by
  decide

/-- Only the two additional nongrowth prefix transitions are checked. -/
private theorem checked_prefix :
    ∀ a : Fin 2, ∀ t : Fin 2,
      carry (stage a t.val) 32 = 0 ∧
      nextWidth (stage a t.val) 32 = 32 ∧
      ∀ i : Fin 32, nextColumns (stage a t.val) 32 i.val =
        stage a (t.val+1) i.val := by
  decide

/-- Exact numeric identities for the displayed new traces. -/
private theorem checked_numeric_steps :
    ∀ a : Fin 2, ∀ t : Fin 8,
      step (twoInverseValue (marker a) t.val) =
        twoInverseValue (marker a) (t.val+1) := by
  decide

/-- The three numeric positions before the imported common tail. -/
private theorem checked_early_nonpal :
    ∀ a : Fin 2, ∀ t : Fin 3,
      ¬ Palindrome (twoInverseValue (marker a) t.val) := by
  decide

private theorem numeric_trace (a : Fin 2) (t : Nat) (ht : t ≤ 8) :
    orbit (number a) t = twoInverseValue (marker a) t := by
  revert ht
  induction t with
  | zero =>
      intro _
      rfl
  | succ t ih =>
      intro ht
      change step (orbit (number a) t) = twoInverseValue (marker a) (t+1)
      rw [ih (by omega)]
      exact checked_numeric_steps a ⟨t, by omega⟩

/-- Bounded source agreement is transported by the existing carry,
output and extended-word congruence APIs. No tail table is rechecked. -/
private theorem pair_step_agreement
    (L : Nat) (r q : Nat → Nat)
    (hr : ∀ i, i < L → r i = q i) :
    nextWidth r L = nextWidth q L ∧
      ∀ i, i < nextWidth q L → nextColumns r L i = nextColumns q L i := by
  have hc := carry_congr_upto r q L hr L (Nat.le_refl L)
  constructor
  · simp only [nextWidth, hc]
  · intro i hi
    unfold nextColumns
    rw [hc]
    by_cases hz : carry q L = 0
    · have hiL : i < L := by simpa only [nextWidth, hz, if_true] using hi
      have hjL : L-1-i < L := by omega
      simp only [hz, if_true, columnSum, reflected,
        output_congr_upto r q L hr i hiL,
        output_congr_upto r q L hr (L-1-i) hjL]
    · simp only [hz, if_false, columnSum, reflected,
        extended_congr_upto r q L hr]

/-- The new time-two word and the old time-one word share every later
actual state, with bounded equality at its changing physical width. -/
private theorem shifted_pair_agreement
    (p q : Nat → Nat)
    (hw : (iterPairs p 32 2).1 = (iterPairs q 32 1).1)
    (he : ∀ i, i < (iterPairs q 32 1).1 →
      (iterPairs p 32 2).2 i = (iterPairs q 32 1).2 i) :
    ∀ k, (iterPairs p 32 (2+k)).1 = (iterPairs q 32 (1+k)).1 ∧
      ∀ i, i < (iterPairs q 32 (1+k)).1 →
        (iterPairs p 32 (2+k)).2 i = (iterPairs q 32 (1+k)).2 i := by
  intro k
  induction k with
  | zero => exact ⟨hw, he⟩
  | succ k ih =>
      obtain ⟨hW, hEq⟩ := ih
      have hn := pair_step_agreement (iterPairs q 32 (1+k)).1
        (iterPairs p 32 (2+k)).2 (iterPairs q 32 (1+k)).2 hEq
      change
        nextWidth (iterPairs p 32 (2+k)).2 (iterPairs p 32 (2+k)).1 =
          nextWidth (iterPairs q 32 (1+k)).2 (iterPairs q 32 (1+k)).1 ∧
        ∀ i, i < nextWidth (iterPairs q 32 (1+k)).2 (iterPairs q 32 (1+k)).1 →
          nextColumns (iterPairs p 32 (2+k)).2 (iterPairs p 32 (2+k)).1 i =
            nextColumns (iterPairs q 32 (1+k)).2 (iterPairs q 32 (1+k)).1 i
      simpa only [hW] using hn

private theorem width_shift (k : Nat) :
    (if 1+k ≤ 1 then 32 else if 1+k = 2 then 33 else 34) = width (2+k) := by
  have h0 : (1+k ≤ 1) ↔ (2+k ≤ 2) := by omega
  have h1 : (1+k = 2) ↔ (2+k = 3) := by omega
  simp only [width, h0, h1]

private theorem carry_shift (k : Nat) :
    (if 1+k = 1 ∨ 1+k = 2 then 1 else 0) = finalCarry (2+k) := by
  have h0 : (1+k = 1) ↔ (2+k = 2) := by omega
  have h1 : (1+k = 2) ↔ (2+k = 3) := by omega
  simp only [finalCarry, h0, h1]

private theorem iterPairs_width_succ_of_zero
    (q : Nat → Nat) (L t : Nat)
    (hc : carry (iterPairs q L t).2 (iterPairs q L t).1 = 0) :
    (iterPairs q L (t+1)).1 = (iterPairs q L t).1 := by
  change nextWidth (iterPairs q L t).2 (iterPairs q L t).1 =
    (iterPairs q L t).1
  simp only [nextWidth, hc, if_true]

/-- The two fixed paired controls have two successive nongrowth ancestors
with positive, 11-divisible, nonzero-unit canonical seeds. The complete
numeric trace and every represented paired state use the SAME seed. -/
theorem fixed_controls_have_two_nongrowth_ancestors
    (x : Nat) (hx : x = 4 ∨ x = 7) :
    ∃ (n : Nat) (d p : Nat → Nat),
      n = twoInverseValue x 0 ∧
      0 < n ∧ n % 11 = 0 ∧ 0 < d 0 ∧ Canonical n d 32 ∧
      Admissible 32 p ∧ (∀ i, i < 32 → columnSum d 32 i = p i) ∧
      (∀ t, t ≤ 8 → orbit n t = twoInverseValue x t) ∧
      carry p 32 = 0 ∧ nextWidth p 32 = 32 ∧
      carry (nextColumns p 32) 32 = 0 ∧
      nextWidth (nextColumns p 32) 32 = 32 ∧
      (∀ i, i < 32 → (iterPairs p 32 2).2 i = fixedControl x i) ∧
      (∀ t, t ≤ 8 →
        (iterPairs p 32 t).1 = if t ≤ 2 then 32 else if t = 3 then 33 else 34) ∧
      (∀ t, t < 7 →
        carry (iterPairs p 32 t).2 (iterPairs p 32 t).1 =
          if t = 2 ∨ t = 3 then 1 else 0) ∧
      (∀ i, i < (iterPairs p 32 7).1 → (iterPairs p 32 7).2 i ≤ 9) ∧
      (∀ t, t ≤ 8 → ∃ dt : Nat → Nat,
        Canonical (orbit n t) dt (if t ≤ 2 then 32 else if t = 3 then 33 else 34) ∧
        ∀ i, i < (if t ≤ 2 then 32 else if t = 3 then 33 else 34) →
          columnSum dt (if t ≤ 2 then 32 else if t = 3 then 33 else 34) i =
            (iterPairs p 32 t).2 i) ∧
      (∀ t, t < 8 → ¬ Palindrome (orbit n t)) ∧
      Palindrome (orbit n 8) := by
  have hex : ∃ a : Fin 2, marker a = x := by
    rcases hx with hx4 | hx7
    · exact ⟨0, by simpa [marker] using hx4.symm⟩
    · exact ⟨1, by simpa [marker] using hx7.symm⟩
  obtain ⟨a, hax⟩ := hex
  let p := stage a 0
  have hnum : number a = twoInverseValue x 0 := by
    simp only [number, hax]
  obtain ⟨hn, hmod, hunit, hlead, hvalue, hd⟩ := checked_initial a
  have hcan : Canonical (number a) (digits a) 32 :=
    ⟨by decide, (fun i hi => (hd ⟨i, hi⟩).1), hlead, hvalue⟩
  have hrep : ∀ i, i < 32 → columnSum (digits a) 32 i = p i :=
    fun i hi => (hd ⟨i, hi⟩).2
  have ha : Admissible 32 p :=
    NormalizationBridge.admissible_congr 32 (columnSum (digits a) 32) p
      (NormalizationBridge.canonical_admissible (number a) (digits a) 32 hcan) hrep
  obtain ⟨hc0, hw0, hs0⟩ := checked_prefix a (0 : Fin 2)
  change carry p 32 = 0 at hc0
  change nextWidth p 32 = 32 at hw0
  have hag0 : ∀ i, i < 32 → nextColumns p 32 i = stage a 1 i :=
    fun i hi => hs0 ⟨i, hi⟩
  obtain ⟨hc1lit, hw1lit, hs1⟩ := checked_prefix a (1 : Fin 2)
  change carry (stage a 1) 32 = 0 at hc1lit
  change nextWidth (stage a 1) 32 = 32 at hw1lit
  have hc1 : carry (nextColumns p 32) 32 = 0 :=
    (carry_congr_upto (nextColumns p 32) (stage a 1) 32 hag0
      32 (Nat.le_refl 32)).trans hc1lit
  have hw1 : nextWidth (nextColumns p 32) 32 = 32 := by
    simp only [nextWidth, hc1, if_true]
  have hadv := pair_step_agreement 32 (nextColumns p 32) (stage a 1) hag0
  have htarget2 : ∀ i, i < 32 →
      nextColumns (nextColumns p 32) 32 i = fixedControl x i := by
    intro i hi
    have hi' : i < nextWidth (stage a 1) 32 := by
      simpa only [hw1lit] using hi
    have hh := (hadv.2 i hi').trans (hs1 ⟨i, hi⟩)
    simpa only [stage, hax] using hh
  have hw2 : (iterPairs p 32 2).1 = 32 := by
    change nextWidth (nextColumns p 32) (nextWidth p 32) = 32
    rw [hw0]
    exact hw1
  have htarget : ∀ i, i < 32 → (iterPairs p 32 2).2 i = fixedControl x i := by
    intro i hi
    change nextColumns (nextColumns p 32) (nextWidth p 32) i = fixedControl x i
    rw [hw0]
    exact htarget2 i hi
  obtain ⟨nOld, dOld, pOld, _, _, _, hcanOld, _, hrepOld, _, hwOld,
      htargetOld, hwidthOld, hcarryOld, hlowOld, hfirstOld, hpalOld⟩ :=
    fixed_controls_have_one_nongrowth_inverse x hx
  have hwOld1 : (iterPairs pOld 32 1).1 = 32 := hwOld
  have hstartW : (iterPairs p 32 2).1 = (iterPairs pOld 32 1).1 :=
    hw2.trans hwOld1.symm
  have hstartE : ∀ i, i < (iterPairs pOld 32 1).1 →
      (iterPairs p 32 2).2 i = (iterPairs pOld 32 1).2 i := by
    intro i hi
    have hi32 : i < 32 := by simpa only [hwOld1] using hi
    exact (htarget i hi32).trans (htargetOld i hi32).symm
  have htail := shifted_pair_agreement p pOld hstartW hstartE
  have hwidth7 : ∀ t, t ≤ 7 → (iterPairs p 32 t).1 = width t := by
    intro t ht
    by_cases hzero : t = 0
    · subst t
      rfl
    by_cases hone : t = 1
    · subst t
      exact hw0
    have htform : 2+(t-2) = t := by omega
    have hh := (htail (t-2)).1.trans
      ((hwidthOld (1+(t-2)) (by omega)).trans (width_shift (t-2)))
    simpa only [htform] using hh
  have hlow : ∀ i, i < (iterPairs p 32 7).1 → (iterPairs p 32 7).2 i ≤ 9 := by
    intro i hi
    have ht := htail 5
    have hiOld : i < (iterPairs pOld 32 6).1 := by
      simpa only [ht.1] using hi
    rw [ht.2 i hiOld]
    exact hlowOld i hiOld
  have ha7 := CarryHistory.iterPairs_admissible p 32 7 ha
  have hzero7 := (DecimalCarry.small_digit_sums_give_palindrome
    (iterPairs p 32 7).1 (iterPairs p 32 7).2
    (carry (iterPairs p 32 7).2) (output (iterPairs p 32 7).2)
    ha7.2.2.2.1 hlow (fun i _ => column_equation (iterPairs p 32 7).2 i) rfl).1
  have hc7 : carry (iterPairs p 32 7).2 (iterPairs p 32 7).1 = 0 :=
    hzero7 _ (Nat.le_refl _)
  have hwidth : ∀ t, t ≤ 8 → (iterPairs p 32 t).1 = width t := by
    intro t ht
    by_cases hseven : t ≤ 7
    · exact hwidth7 t hseven
    have ht8 : t = 8 := by omega
    subst t
    have hW7 : (iterPairs p 32 7).1 = 34 := hwidth7 7 (by decide)
    exact (iterPairs_width_succ_of_zero p 32 7 hc7).trans hW7
  have hcarry : ∀ t, t < 7 →
      carry (iterPairs p 32 t).2 (iterPairs p 32 t).1 = finalCarry t := by
    intro t ht
    by_cases hzero : t = 0
    · subst t
      exact hc0
    by_cases hone : t = 1
    · subst t
      change carry (nextColumns p 32) (nextWidth p 32) = 0
      rw [hw0]
      exact hc1
    have htform : 2+(t-2) = t := by omega
    obtain ⟨hW, hEq⟩ := htail (t-2)
    have hh :
        carry (iterPairs p 32 (2+(t-2))).2 (iterPairs p 32 (2+(t-2))).1 =
        carry (iterPairs pOld 32 (1+(t-2))).2 (iterPairs pOld 32 (1+(t-2))).1 := by
      rw [hW]
      exact carry_congr_upto _ _ _ hEq _ (Nat.le_refl _)
    have hc := hh.trans
      ((hcarryOld (1+(t-2)) (by omega)).trans (carry_shift (t-2)))
    simpa only [htform] using hc
  obtain ⟨dNew2, hcanNew2, hrepNew2⟩ :=
    iterPairs_representation (number a) (digits a) p 32 2 hcan hrep
  rw [hw2] at hcanNew2 hrepNew2
  obtain ⟨dOld1, hcanOld1, hrepOld1⟩ :=
    iterPairs_representation nOld dOld pOld 32 1 hcanOld hrepOld
  rw [hwOld1] at hcanOld1 hrepOld1
  have hnewStep := step_eq_word_value (orbit (number a) 2) dNew2 (fixedControl x) 32
    hcanNew2 (fun i hi => (hrepNew2 i hi).trans (htarget i hi))
  have holdStep := step_eq_word_value (orbit nOld 1) dOld1 (fixedControl x) 32
    hcanOld1 (fun i hi => (hrepOld1 i hi).trans (htargetOld i hi))
  have hjoin : orbit (number a) 3 = orbit nOld 2 := hnewStep.trans holdStep.symm
  have horbit : ∀ k, orbit (number a) (3+k) = orbit nOld (2+k) := by
    intro k
    induction k with
    | zero => exact hjoin
    | succ k ih =>
        change step (orbit (number a) (3+k)) = step (orbit nOld (2+k))
        exact congrArg step ih
  have hfirst : ∀ t, t < 8 → ¬ Palindrome (orbit (number a) t) := by
    intro t ht
    by_cases hearly : t < 3
    · have hh := checked_early_nonpal a ⟨t, hearly⟩
      simpa only [numeric_trace a t (by omega)] using hh
    · have htform : 3+(t-3) = t := by omega
      have heq := horbit (t-3)
      rw [htform] at heq
      simpa only [heq] using hfirstOld (2+(t-3)) (by omega)
  have hpal : Palindrome (orbit (number a) 8) := by
    have hh : orbit (number a) 8 = orbit nOld 7 := horbit 5
    rw [hh]
    exact hpalOld
  have htrace : ∀ t, t ≤ 8 → orbit (number a) t = twoInverseValue x t := by
    intro t ht
    simpa only [hax] using numeric_trace a t ht
  have hreal : ∀ t, t ≤ 8 → ∃ dt : Nat → Nat,
      Canonical (orbit (number a) t) dt (width t) ∧
      ∀ i, i < width t → columnSum dt (width t) i = (iterPairs p 32 t).2 i := by
    intro t ht
    obtain ⟨dt, hc, hr⟩ := iterPairs_representation (number a) (digits a) p 32 t hcan hrep
    refine ⟨dt, ?_, ?_⟩
    · simpa only [hwidth t ht] using hc
    · simpa only [hwidth t ht] using hr
  exact ⟨number a, digits a, p, hnum, hn, hmod, hunit, hcan, ha, hrep,
    htrace, hc0, hw0, hc1, hw1, htarget, hwidth, hcarry, hlow, hreal, hfirst, hpal⟩

#print axioms fixed_controls_have_two_nongrowth_ancestors

end P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsTwoInverses
