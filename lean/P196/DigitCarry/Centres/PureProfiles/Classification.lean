import P196.DigitCarry.Centres.PureProfiles.Necessity

namespace PaperPureProfiles

open Agent422BaseDigits

theorem base_two_empty (L : Nat) (q : Nat → Nat) : ¬ Pure 2 L q := by
  rintro ⟨c,hc⟩
  have hp := hc.positive
  have hl := hc.low
  omega

/-- The full successor word of every forced 0110 repetition, including the
case in which the two emitted values coincide at the neutral symbol. -/
theorem pattern_successor (b L c : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) (hmod : L%4=0)
    (hshape : ∀ i, i<L → q i=pattern c (2*(b-1)-c) i) :
    carry b q L=0 ∧ nextWidth b q L=L ∧
      ∀ i, i<L → nextColumns b q L i=pattern (2*c+1) (2*(b-1)-(2*c+1)) i := by
  have ha := hp.admissible
  have hc := hp.low
  have hbits : ∀ i, i<L → highBit b q i=patternBit i := by
    intro i hi
    have he := hshape i hi
    by_cases h : i%4=0 ∨ i%4=3
    · simp only [pattern,h,if_true] at he
      rw [pure_low_bit b L c q hp i he]
      simp [patternBit,h]
    · simp only [pattern,h,if_false] at he
      rw [pure_high_bit b L c q hp i he]
      simp [patternBit,h]
  have h0 : q 0=c := by simpa [pattern] using hshape 0 ha.1
  have hz : carry b q L=0 := by
    rw [final_carry b L q hb ha (pure_nonneutral b L c q hp)]
    exact pure_low_bit b L c q hp 0 h0
  have hw : nextWidth b q L=L := by simp [nextWidth,hz]
  refine ⟨hz,hw,?_⟩
  intro i hi
  have hbefore : beforeBit b q i=(if i=0 then 0 else patternBit (i-1)) := by
    unfold beforeBit
    split
    · rfl
    · exact hbits (i-1) (by omega)
  have hafter : afterBit b q L i=(if i+1<L then patternBit (i+1) else 0) := by
    unfold afterBit
    split
    · exact hbits (i+1) (by assumption)
    · rfl
  have hsum : beforeBit b q i+afterBit b q L i=1 := by
    rw [hbefore,hafter]
    exact pattern_neighbor_bits L i hmod hi
  have he := no_overflow_refolding b L q hb ha (pure_nonneutral b L c q hp) hz i hi
  have hs := hshape i hi
  by_cases h : i%4=0 ∨ i%4=3
  · simp only [pattern,h,if_true] at hs ⊢
    rw [hs,pure_low_bit b L c q hp i hs] at he
    simp only [Nat.mul_zero,Nat.sub_zero] at he
    omega
  · simp only [pattern,h,if_false] at hs ⊢
    rw [hs,pure_high_bit b L c q hp i hs] at he
    simp only [Nat.mul_one] at he
    omega

/-- The exact pure-to-pure classification, with both values required to occur
and the neutral-output exception retained. No width or period cap is imposed. -/
theorem pure_successor_iff (b L c : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) :
    Pure b (nextWidth b q L) (nextColumns b q L) ↔
      L%4=0 ∧ (∀ i, i<L → q i=pattern c (2*(b-1)-c) i) ∧ 2*c+1≠b-1 := by
  constructor
  · intro hn
    exact (pure_successor_necessary b L c q hb hp hn).2
  · rintro ⟨hmod,hshape,hne⟩
    obtain ⟨_,hw,hout⟩ := pattern_successor b L c q hb hp hmod hshape
    rw [hw]
    have hc := hp.low
    exact pure_of_pattern b L (2*c+1) (nextColumns b q L) hp.admissible.1 hmod
      (by omega) (by omega) hne hout

/-- Literal repeated-four-block form of the paper's statement: L=4r, r≥1. -/
theorem pure_successor_repetition_iff (b L c : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) :
    Pure b (nextWidth b q L) (nextColumns b q L) ↔
      ∃ r, 0<r ∧ L=4*r ∧
        (∀ i, i<L → q i=pattern c (2*(b-1)-c) i) ∧ 2*c+1≠b-1 := by
  rw [pure_successor_iff b L c q hb hp]
  constructor
  · rintro ⟨hmod,hshape,hne⟩
    have hdiv := Nat.mod_add_div L 4
    have hL := hp.admissible.1
    exact ⟨L/4,by omega,by omega,hshape,hne⟩
  · rintro ⟨r,_,he,hshape,hne⟩
    exact ⟨by omega,hshape,hne⟩

theorem neutral_pattern_successor (b L c : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) (hmod : L%4=0)
    (hshape : ∀ i, i<L → q i=pattern c (2*(b-1)-c) i) (he : 2*c+1=b-1) :
    ∀ i, i<L → nextColumns b q L i=b-1 := by
  intro i hi
  have h := (pattern_successor b L c q hb hp hmod hshape).2.2 i hi
  rw [he] at h
  have hsub : 2*(b-1)-(b-1)=b-1 := by omega
  simpa [pattern,hsub] using h

/-- The paper's constant-run corollary, quantified over every triple of
consecutive input positions. -/
theorem three_constant_positions_exit (b L c : Nat) (q : Nat → Nat)
    (hb : 2≤b) (hp : PureWith b L q c) (i : Nat) (hi : i+2<L)
    (h01 : q i=q (i+1)) (h12 : q (i+1)=q (i+2)) :
    ¬ Pure b (nextWidth b q L) (nextColumns b q L) := by
  intro hn
  have hs := (pure_successor_necessary b L c q hb hp hn).2.2.1
  have h0 := hs i (by omega)
  have h1 := hs (i+1) (by omega)
  have h2 := hs (i+2) hi
  have hc := hp.low
  unfold pattern at h0 h1 h2
  split at h0 <;> split at h1 <;> split at h2 <;> omega

/-- Integer-level classification: the output profile in the iff is formed
from canonical digits of the ordinary numeric successor, at its actual width. -/
theorem ordinary_pure_successor_classification (b : Nat) (hb : 1<b) (n : Nat)
    (d : Nat → Nat) (L c : Nat) (hcan : Canonical b n d L)
    (hp : PureWith b L (columnSum d L) c) :
    ∃ e K, Canonical b (step b hb n) e K ∧
      (Pure b K (columnSum e K) ↔
        ∃ r, 0<r ∧ L=4*r ∧
          (∀ i, i<L → columnSum d L i=pattern c (2*(b-1)-c) i) ∧ 2*c+1≠b-1) := by
  refine ⟨extended b (columnSum d L) L,nextWidth b (columnSum d L) L,
    canonical_next b hb n d (columnSum d L) L hcan (fun _ _ => rfl),?_⟩
  exact pure_successor_repetition_iff b L c (columnSum d L) (by omega) hp

end PaperPureProfiles
