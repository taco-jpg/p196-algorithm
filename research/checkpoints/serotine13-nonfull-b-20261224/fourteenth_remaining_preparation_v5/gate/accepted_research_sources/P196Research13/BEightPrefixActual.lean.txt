import P196Research13.BEightPrefixCert
import DeltaOneTripleOverflowActual

/-! Physical adapter for the original eight-row clock10011000. Every row,
successor coefficient, and centre is retained. The source restriction is
the literal original prefix[11,7,0], not a predicate on emitted letters. -/
namespace P196Research13.BEightPrefix

open DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow
open Direct196Overflow.DeltaOneTripleOverflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def width8 (k j : Nat) : Nat :=
  2 * k + if j = 0 then 0 else if j ≤ 3 then 1 else if j = 4 then 2 else 3

def overflow8 (j : Nat) : Nat := if j = 0 ∨ j = 3 ∨ j = 4 then 1 else 0

def state8 (k : Nat) (q : Nat → Nat → Nat) (j i : Nat) : FState :=
  actualState (width8 k j) (q j) i

def ports8 (k : Nat) (q : Nat → Nat → Nat) (i : Nat) : List FState :=
  [state8 k q 0 i,state8 k q 1 i,state8 k q 2 i,state8 k q 3 i,
   state8 k q 4 i,state8 k q 5 i,state8 k q 6 i,state8 k q 7 i]

def node8 (m : Nat) (q : Nat → Nat → Nat) (i : Nat) : Node :=
  ⟨ports8 (m + 3) q i,grammarAt m i⟩

private theorem initial8_actual (k : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ j, j < 8 → Admissible (width8 k j) (q j))
    (hc : ∀ j, j < 8 → carry (q j) (width8 k j) = overflow8 j) :
    ports8 k q 0 = clock8.map initial := by
  have h (j : Nat) (hj : j < 8) :
      state8 k q j 0 = initial (overflow8 j) := by
    unfold state8
    rw [actual_initial (width8 k j) (q j) (ha j hj),hc j hj]
  simp only [ports8,h 0 (by decide),h 1 (by decide),h 2 (by decide),
    h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]
  rfl

private theorem actual8_step (k : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ j, j < 8 → Admissible (width8 k j) (q j))
    (hn : ∀ j, j < 8 → ∀ i, i < width8 k (j + 1) →
      nextColumns (q j) (width8 k j) i = q (j + 1) i)
    (i : Nat) (hi : i < k) :
    PhysicalStep (ports8 k q i) (q 0 i) (ports8 k q (i + 1)) (q 8 i) := by
  have hb (j : Nat) : k ≤ width8 k j / 2 := by unfold width8; omega
  have hl (j : Nat) : k ≤ width8 k j := by unfold width8; omega
  have ht (j : Nat) (hj : j < 8) :
      Transition (state8 k q j i) (q j i) (state8 k q j (i + 1)) :=
    actual_transition (width8 k j) (q j) (ha j hj) i (by have := hb j; omega)
  have he (j : Nat) (hj : j < 8) :
      emit (state8 k q j i) (q j i) (state8 k q j (i + 1)).high = q (j + 1) i :=
    (actual_emit (width8 k j) (q j) (ha j hj) i (by have := hb j; omega)).trans
      (hn j hj i (by have := hl (j + 1); omega))
  simp only [ports8,PhysicalStep,he 0 (by decide),he 1 (by decide),
    he 2 (by decide),he 3 (by decide),he 4 (by decide),he 5 (by decide),
    he 6 (by decide),he 7 (by decide)]
  exact ⟨ht 0 (by decide),ht 1 (by decide),ht 2 (by decide),ht 3 (by decide),
    ht 4 (by decide),ht 5 (by decide),ht 6 (by decide),ht 7 (by decide),trivial⟩

private theorem actual8_input (m i : Nat) (q : Nat → Nat → Nat) (hm : 4 ≤ m)
    (ha : Admissible (width8 (m + 3) 0) (q 0))
    (hp : wordPrefix (q 0) 3 = [11,7,0]) (hi : i < m + 3) :
    q 0 i ∈ inputs (grammarAt m i) := by
  have hb : q 0 i ≤ 18 := ha.2.2.1 i (by simp [width8]; omega)
  have hval (j : Nat) (hj : j < 3) :
      q 0 j = ([11,7,0] : List Nat).getD j 0 :=
    ZeroGapBWhole.prefix_value (q 0) 3 [11,7,0] hp j hj
  by_cases h0 : i = 0
  · subst i
    rw [hval 0 (by decide)]
    simp [inputs,grammarAt]
  by_cases h1 : i = 1
  · subst i
    rw [hval 1 (by decide)]
    simp [inputs,grammarAt,show 1 ≤ m + 2 by omega,
      show min (1 : Nat) 6 = 1 by decide]
  by_cases h2 : i = 2
  · subst i
    rw [hval 2 (by decide)]
    simp [inputs,grammarAt,show 2 ≤ m + 2 by omega,
      show min (2 : Nat) 6 = 2 by decide]
  have hg : 3 ≤ grammarAt m i := by
    unfold grammarAt
    split
    · exact Nat.le_min.mpr ⟨by omega,by decide⟩
    · omega
  simp only [inputs,if_neg (by omega : grammarAt m i ≠ 0),
    if_neg (by omega : grammarAt m i ≠ 1),
    if_neg (by omega : grammarAt m i ≠ 2),List.mem_range]
  omega

private theorem actual8_reachable (m : Nat) (q : Nat → Nat → Nat) (hm : 4 ≤ m)
    (ha : ∀ j, j < 8 → Admissible (width8 (m + 3) j) (q j))
    (hc : ∀ j, j < 8 → carry (q j) (width8 (m + 3) j) = overflow8 j)
    (hn : ∀ j, j < 8 → ∀ i, i < width8 (m + 3) (j + 1) →
      nextColumns (q j) (width8 (m + 3) j) i = q (j + 1) i)
    (hsource : wordPrefix (q 0) 3 = [11,7,0])
    (hp : wordPrefix (q 8) (m + 4) = ZeroGapB.target m 11) :
    ∀ i, i ≤ m + 3 → Reach8 (node8 m q i) := by
  intro i hi
  induction i with
  | zero =>
      have hzero : node8 m q 0 = initial8 := by
        unfold node8 initial8
        rw [initial8_actual (m + 3) q ha hc]
        rfl
      rw [hzero]
      exact Reach8.start
  | succ i ih =>
      obtain ⟨hg,ht⟩ := exported_grammar_step (q 8) m i hm hp (by omega)
      exact Reach8.step (ih (by omega))
        (actual8_input m i q hm (ha 0 (by decide)) hsource (by omega))
        (actual8_step (m + 3) q ha hn i (by omega)) hg ht

private theorem actual8_flush (k : Nat) (q : Nat → Nat → Nat) (hk : 1 ≤ k)
    (ha : ∀ j, j < 8 → Admissible (width8 k j) (q j))
    (hc : ∀ j, j < 8 → carry (q j) (width8 k j) = overflow8 j)
    (hn : ∀ j, j < 8 → ∀ i, i < width8 k (j + 1) →
      nextColumns (q j) (width8 k j) i = q (j + 1) i) :
    PhysicalFlush (ports8 k q k) [] none [q 8 k] (some (q 8 (k + 1))) := by
  have h0 : PhysicalTail (state8 k q 0 k) [] none [] (some (q 1 k)) := by
    apply exported_even_overflow_tail k (q 0) (q 1)
    · simpa [width8] using ha 0 (by decide)
    · simpa [width8,overflow8] using hc 0 (by decide)
    · simpa [width8] using hn 0 (by decide) k (by simp [width8]; omega)
  have hnsmall (j : Nat) (hj : j = 1 ∨ j = 2) :
      PhysicalTail (state8 k q j k) [] (some (q j k)) [] (some (q (j + 1) k)) := by
    have hw : width8 k j = 2 * k + 1 := by rcases hj with rfl | rfl <;> rfl
    have hj8 : j < 8 := by omega
    have hcar : overflow8 j = 0 := by rcases hj with rfl | rfl <;> rfl
    have h := exported_odd_nongrowth_tail k (q j) (q (j + 1))
      (by rw [← hw]; exact ha j hj8)
      (by rw [← hw]; exact (hc j hj8).trans hcar)
      (by rw [← hw]; exact hn j hj8 k (by unfold width8; omega))
    simpa only [state8,hw] using h
  have h1 := hnsmall 1 (Or.inl rfl)
  have h2 := hnsmall 2 (Or.inr rfl)
  have h3 : PhysicalTail (state8 k q 3 k) [] (some (q 3 k)) [q 4 k] none := by
    apply exported_odd_overflow_tail k (q 3) (q 4)
    · simpa [width8] using ha 3 (by decide)
    · simpa [width8,overflow8] using hc 3 (by decide)
    · simpa [width8] using hn 3 (by decide) k (by simp [width8]; omega)
  have ht (j : Nat) (hj : j < 8) (hj4 : 4 ≤ j)
      (c d : Option Nat) (hf : PhysicalTail (state8 k q j (k + 1)) [] c [] d) :
      PhysicalTail (state8 k q j k) [q j k] c [q (j + 1) k] d := by
    have hb : k < width8 k j / 2 := by
      simp only [width8,if_neg (by omega : j ≠ 0),if_neg (by omega : ¬ j ≤ 3)]
      split <;> omega
    apply exported_prepend_tail _ (state8 k q j (k + 1)) _ _ _ _ []
    · exact actual_transition (width8 k j) (q j) (ha j hj) k hb
    · exact (actual_emit (width8 k j) (q j) (ha j hj) k hb).trans
        (hn j hj k (by unfold width8; omega))
    · exact hf
  have hw4 : 2 * (k + 1) = width8 k 4 := by simp [width8]; omega
  have h4end : PhysicalTail (state8 k q 4 (k + 1)) [] none []
      (some (q 5 (k + 1))) := by
    have h := exported_even_overflow_tail (k + 1) (q 4) (q 5)
      (by rw [hw4]; exact ha 4 (by decide))
      (by rw [hw4]; simpa [overflow8] using hc 4 (by decide))
      (by rw [hw4]; exact hn 4 (by decide) (k + 1) (by simp [width8]; omega))
    simpa only [hw4,state8] using h
  have h4 := ht 4 (by decide) (by decide) none (some (q 5 (k + 1))) h4end
  have hnend (j : Nat) (hj : j < 8) (hj5 : 5 ≤ j) :
      PhysicalTail (state8 k q j (k + 1)) [] (some (q j (k + 1))) []
        (some (q (j + 1) (k + 1))) := by
    have hw : 2 * (k + 1) + 1 = width8 k j := by
      simp only [width8,if_neg (by omega : j ≠ 0),if_neg (by omega : ¬ j ≤ 3),
        if_neg (by omega : j ≠ 4)]
      omega
    have hwNext : width8 k (j + 1) = 2 * k + 3 := by
      simp only [width8,if_neg (by omega : j + 1 ≠ 0),
        if_neg (by omega : ¬ j + 1 ≤ 3),if_neg (by omega : j + 1 ≠ 4)]
    have hcar : overflow8 j = 0 := by simp [overflow8,show j ≠ 0 by omega,
      show j ≠ 3 by omega,show j ≠ 4 by omega]
    have h := exported_odd_nongrowth_tail (k + 1) (q j) (q (j + 1))
      (by rw [hw]; exact ha j hj)
      (by rw [hw]; exact (hc j hj).trans hcar)
      (by rw [hw]; exact hn j hj (k + 1) (by rw [hwNext]; omega))
    simpa only [hw,state8] using h
  have h5 := ht 5 (by decide) (by decide) _ _ (hnend 5 (by decide) (by decide))
  have h6 := ht 6 (by decide) (by decide) _ _ (hnend 6 (by decide) (by decide))
  have h7 := ht 7 (by decide) (by decide) _ _ (hnend 7 (by decide) (by decide))
  exact ⟨[],some (q 1 k),h0,[],some (q 2 k),h1,[],some (q 3 k),h2,
    [q 4 k],none,h3,[q 5 k],some (q 5 (k + 1)),h4,
    [q 6 k],some (q 6 (k + 1)),h5,[q 7 k],some (q 7 (k + 1)),h6,
    [q 8 k],some (q 8 (k + 1)),h7,rfl,rfl⟩

theorem eight_rows_impossible (m : Nat) (q : Nat → Nat → Nat) (hm : 4 ≤ m)
    (ha : ∀ j, j < 8 → Admissible (width8 (m + 3) j) (q j))
    (hc : ∀ j, j < 8 → carry (q j) (width8 (m + 3) j) = overflow8 j)
    (hn : ∀ j, j < 8 → ∀ i, i < width8 (m + 3) (j + 1) →
      nextColumns (q j) (width8 (m + 3) j) i = q (j + 1) i)
    (hsource : wordPrefix (q 0) 3 = [11,7,0])
    (hp : wordPrefix (q 8) (m + 4) = ZeroGapB.target m 11)
    (hz : q 8 (m + 4) = 0) : False := by
  have hr := actual8_reachable m q hm ha hc hn hsource hp (m + 3) (by omega)
  have hf := actual8_flush (m + 3) q (by omega) ha hc hn
  have hlast : q 8 (m + 3) = 11 := by
    simpa using exported_target_letter (q 8) m (m + 3) hp (by omega)
  rw [hlast,show m + 3 + 1 = m + 4 by omega,hz] at hf
  exact original_eight_no_close (node8 m q (m + 3)) hr [11] hf
    (by simp [node8,grammarAt,grammarTail,nextG])

theorem canonical_eight_rows_impossible
    (m : Nat) (q : Nat → Nat → Nat) (hm : 4 ≤ m)
    (ha : ∀ j, j < 8 → Admissible (width8 (m + 3) j) (q j))
    (hc : ∀ j, j < 8 → carry (q j) (width8 (m + 3) j) = overflow8 j)
    (hn : ∀ j, j < 8 → ∀ i, i < width8 (m + 3) (j + 1) →
      nextColumns (q j) (width8 (m + 3) j) i = q (j + 1) i)
    (hsource : wordPrefix (q 0) 3 = [11,7,0])
    (hp : wordPrefix (q 8) (m + 4) = ZeroGapB.target m 11)
    (n : Nat) (d : Nat → Nat)
    (hcan : Canonical n d (2 * (m + 4) + 1))
    (hq : ∀ i, i < 2 * (m + 4) + 1 → q 8 i = columnSum d (2 * (m + 4) + 1) i)
    (hcarry : carry (columnSum d (2 * (m + 4) + 1)) (2 * (m + 4) + 1) = 1)
    (hpal : Lychrel196.Palindrome (Lychrel196.step n)) : False := by
  have hz := (hq (m + 4) (by omega)).trans
    (centre_zero_of_overflow_palindrome n (m + 4) d hcan hcarry hpal)
  exact eight_rows_impossible m q hm ha hc hn hsource hp hz

#print axioms eight_rows_impossible
#print axioms canonical_eight_rows_impossible

end P196Research13.BEightPrefix
