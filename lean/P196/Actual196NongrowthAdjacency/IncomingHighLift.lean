import P196.Foundations.LychrelDigitSums

/-!
Exact whole-word overflowing predecessor for a bounded overlap row.
The ordinary successor is retained. No orbit196 occurrence is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.IncomingHighLift
open DecimalDigits FoldedDecimal Lychrel196
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def highLift (c : Nat → Nat) (i : Nat) : Nat := 9 + c i
def overlap (c : Nat → Nat) (i : Nat) : Nat :=
  c i + if i = 0 then 0 else c (i - 1)

/-- The low boundary is0; every later carry is1, including the terminal. -/
theorem highLift_carry (c : Nat → Nat) (L : Nat)
    (hL : 0 < L) (h0 : 0 < c 0)
    (hb : ∀ i, i < L → c i ≤ 9) :
    ∀ i, i ≤ L → carry (highLift c) i = if i = 0 then 0 else 1 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hci := hb i (by omega)
    simp only [carry, highLift, Nat.succ_ne_zero, if_false]
    rw [ih (by omega)]
    by_cases hz : i = 0
    · subst i
      simp only [if_true]
      have hc0 := hb 0 hL
      omega
    · simp only [hz, if_false]
      omega

theorem highLift_overflow (c : Nat → Nat) (L : Nat)
    (hL : 0 < L) (h0 : 0 < c 0)
    (hb : ∀ i, i < L → c i ≤ 9) : carry (highLift c) L = 1 := by
  simpa only [if_neg (Nat.ne_of_gt hL)] using
    highLift_carry c L hL h0 hb L (Nat.le_refl L)

theorem highLift_output_zero (c : Nat → Nat) (L : Nat)
    (hL : 0 < L) (h0 : 0 < c 0)
    (hb : ∀ i, i < L → c i ≤ 9) :
    DecimalDigits.output (highLift c) 0 = c 0 - 1 := by
  have hc0 := hb 0 hL
  change (9 + c 0 + 0) % 10 = c 0 - 1
  omega

theorem highLift_output_pos (c : Nat → Nat) (L : Nat)
    (hL : 0 < L) (h0 : 0 < c 0)
    (hb : ∀ i, i < L → c i ≤ 9)
    (i : Nat) (hi0 : 0 < i) (hi : i < L) :
    DecimalDigits.output (highLift c) i = c i := by
  have hci := hb i hi
  unfold DecimalDigits.output
  rw [highLift_carry c L hL h0 hb i (by omega)]
  simp only [highLift, if_neg (Nat.ne_of_gt hi0)]
  omega

/-- Complete overflow image, including both exterior columns. -/
theorem highLift_next (c : Nat → Nat) (L : Nat)
    (hL : 0 < L) (h0 : 0 < c 0)
    (hb : ∀ i, i < L → c i ≤ 9)
    (hs : ∀ i, i < L → c i = c (L - 1 - i)) (hz : c L = 0) :
    ∀ i, i < L + 1 → nextColumns (highLift c) L i = overlap c i := by
  intro i hi
  have hov := highLift_overflow c L hL h0 hb
  simp only [nextColumns, hov, Nat.one_ne_zero, if_false, columnSum, reflected]
  have hind : L + 1 - 1 - i = L - i := by omega
  rw [hind]
  by_cases hi0 : i = 0
  · subst i
    simp only [extended, hL, if_true, Nat.sub_zero, Nat.lt_irrefl, if_false,
      hov, overlap, Nat.add_zero]
    rw [highLift_output_zero c L hL h0 hb]
    omega
  · by_cases hiL : i = L
    · subst i
      have hlast : c (L - 1) = c 0 := by simpa using (hs 0 hL).symm
      simp only [extended, Nat.lt_irrefl, if_false, Nat.sub_self, hL, if_true,
        hov, overlap, hz, hi0, Nat.zero_add]
      rw [highLift_output_zero c L hL h0 hb, hlast]
      omega
    · have hi' : i < L := by omega
      have hm0 : 0 < L - i := by omega
      have hmL : L - i < L := by omega
      simp only [extended, hi', hmL, if_true, overlap, hi0, if_false]
      rw [highLift_output_pos c L hL h0 hb i (by omega) hi',
        highLift_output_pos c L hL h0 hb (L - i) hm0 hmL]
      have hsym := hs (L - i) hmL
      have hm : L - 1 - (L - i) = i - 1 := by omega
      rw [hm] at hsym
      rw [hsym]

theorem highLift_admissible_even (c : Nat → Nat) (L : Nat)
    (hL : 0 < L) (he : L % 2 = 0) (h0 : 0 < c 0)
    (hb : ∀ i, i < L → c i ≤ 9)
    (hs : ∀ i, i < L → c i = c (L - 1 - i)) :
    Admissible L (highLift c) := by
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · simp only [highLift]
    omega
  · intro i hi
    have hci := hb i hi
    simp only [highLift]
    omega
  · intro i hi
    simp only [highLift, hs i hi]
  · intro i hi hc
    omega

theorem highLift_realizable_even (c : Nat → Nat) (L : Nat)
    (hL : 0 < L) (he : L % 2 = 0) (h0 : 0 < c 0)
    (hb : ∀ i, i < L → c i ≤ 9)
    (hs : ∀ i, i < L → c i = c (L - 1 - i)) :
    ∃ n d, 0 < n ∧ Canonical n d L ∧
      (∀ i, i < L → columnSum d L i = highLift c i) := by
  have ha := highLift_admissible_even c L hL he h0 hb hs
  exact valid_word_realizable (highLift c) L
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2

/-- The overlap is the literal row of step n, not an independent word. -/
theorem canonical_highLift_successor (n : Nat) (d c : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (h0 : 0 < c 0)
    (hb : ∀ i, i < L → c i ≤ 9)
    (hs : ∀ i, i < L → c i = c (L - 1 - i)) (hz : c L = 0)
    (hr : ∀ i, i < L → columnSum d L i = highLift c i) :
    carry (columnSum d L) L = 1 ∧
      ∃ e, Canonical (step n) e (L + 1) ∧
        ∀ i, i < L + 1 → columnSum e (L + 1) i = overlap c i := by
  have hov := highLift_overflow c L hcan.1 h0 hb
  have hactual : carry (columnSum d L) L = 1 :=
    (carry_congr_upto _ _ L hr L (Nat.le_refl L)).trans hov
  refine ⟨hactual, ?_⟩
  obtain ⟨e, he, hrep⟩ := representation_next n d (highLift c) L hcan hr
  have hw : nextWidth (highLift c) L = L + 1 := by
    simp only [nextWidth, hov, Nat.one_ne_zero, if_false]
  rw [hw] at he hrep
  exact ⟨e, he, fun i hi => (hrep i hi).trans
    (highLift_next c L hcan.1 h0 hb hs hz i hi)⟩

#print axioms highLift_carry
#print axioms highLift_overflow
#print axioms highLift_next
#print axioms highLift_admissible_even
#print axioms highLift_realizable_even
#print axioms canonical_highLift_successor
end P196.Actual196NongrowthAdjacency.IncomingHighLift

