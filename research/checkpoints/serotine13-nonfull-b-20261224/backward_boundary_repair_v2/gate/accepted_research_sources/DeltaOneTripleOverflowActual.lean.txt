import DeltaOneTripleOverflowCert
import P196.Direct196Overflow.ZeroGapBSecondActual

/-! The finite certificate is consumed by six SAME-word actual folded
carry paths. The hypothesis uses the delta-one width, the complete centre,
and a B prefix; it does not assume reachability from196. -/
namespace Direct196Overflow.DeltaOneTripleOverflow
open DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def width (k j : Nat) : Nat := 2 * k + min j 3
def stateAt (k : Nat) (q : Nat → Nat → Nat) (j i : Nat) : FState :=
  actualState (width k j) (q j) i
def portsAt (k : Nat) (q : Nat → Nat → Nat) (i : Nat) : List FState :=
  [stateAt k q 0 i,stateAt k q 1 i,stateAt k q 2 i,
   stateAt k q 3 i,stateAt k q 4 i,stateAt k q 5 i]

def grammarAt (m i : Nat) : Nat := if i ≤ m + 2 then min i 6 else 7
def nodeAt (m : Nat) (q : Nat → Nat → Nat) (i : Nat) : Node :=
  ⟨portsAt (m + 3) q i,grammarAt m i⟩

private theorem initial_actual (k : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ j, j < 6 → Admissible (width k j) (q j))
    (hc : ∀ j, j < 6 → carry (q j) (width k j) = if j < 3 then 1 else 0) :
    portsAt k q 0 = clock.map initial := by
  have h (j : Nat) (hj : j < 6) :
      stateAt k q j 0 = initial (if j < 3 then 1 else 0) := by
    unfold stateAt
    rw [actual_initial (width k j) (q j) (ha j hj),hc j hj]
  simp only [portsAt,h 0 (by decide),h 1 (by decide),h 2 (by decide),
    h 3 (by decide),h 4 (by decide),h 5 (by decide)]
  rfl

private theorem actual_step (k : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ j, j < 6 → Admissible (width k j) (q j))
    (hn : ∀ j, j < 6 → ∀ i, i < width k (j + 1) →
      nextColumns (q j) (width k j) i = q (j + 1) i)
    (i : Nat) (hi : i < k) :
    PhysicalStep (portsAt k q i) (q 0 i) (portsAt k q (i + 1)) (q 6 i) := by
  have hb (j : Nat) : k ≤ width k j / 2 := by unfold width; omega
  have hl (j : Nat) : k ≤ width k j := by unfold width; omega
  have ht (j : Nat) (hj : j < 6) :
      Transition (stateAt k q j i) (q j i) (stateAt k q j (i + 1)) :=
    actual_transition (width k j) (q j) (ha j hj) i (by have := hb j; omega)
  have he (j : Nat) (hj : j < 6) :
      emit (stateAt k q j i) (q j i) (stateAt k q j (i + 1)).high = q (j + 1) i :=
    (actual_emit (width k j) (q j) (ha j hj) i (by have := hb j; omega)).trans
      (hn j hj i (by have := hl (j + 1); omega))
  simp only [portsAt,PhysicalStep,he 0 (by decide),he 1 (by decide),
    he 2 (by decide),he 3 (by decide),he 4 (by decide),he 5 (by decide)]
  exact ⟨ht 0 (by decide),ht 1 (by decide),ht 2 (by decide),
    ht 3 (by decide),ht 4 (by decide),ht 5 (by decide),trivial⟩

private theorem target_letter (q : Nat → Nat) (m i : Nat)
    (hp : wordPrefix q (m + 4) = ZeroGapB.target m 11)
    (hi : i < m + 4) :
    q i = if i < 2 then 11 else if i < m + 2 then 0 else 11 := by
  rw [ZeroGapBWhole.prefix_value q (m + 4) (ZeroGapB.target m 11) hp i hi]
  by_cases h0 : i = 0
  · subst i; rfl
  by_cases h1 : i = 1
  · subst i; rfl
  have h2 : 2 ≤ i := by omega
  rw [show i = (i - 2) + 2 by omega]
  change (List.replicate m 0 ++ [11,11]).getD (i - 2) 0 = _
  by_cases hz : i < m + 2
  · have hm : i - 2 < m := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hm)]
    simp [List.getElem?_replicate,hm,show ¬ (i - 2 + 2 < 2) by omega,
      show i - 2 + 2 < m + 2 by omega]
  · have hm : m ≤ i - 2 := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simpa using hm)]
    simp only [List.length_replicate]
    have he : i - 2 - m = 0 ∨ i - 2 - m = 1 := by omega
    rcases he with he | he <;>
      simp [he,show ¬ (i - 2 + 2 < 2) by omega,
        show ¬ (i - 2 + 2 < m + 2) by omega]

private theorem grammar_step (q : Nat → Nat) (m i : Nat) (hm : 4 ≤ m)
    (hp : wordPrefix q (m + 4) = ZeroGapB.target m 11) (hi : i < m + 3) :
    nextG (grammarAt m i) (q i) = some (grammarAt m (i + 1)) ∧
      grammarAt m (i + 1) ≠ 8 := by
  rw [target_letter q m i hp (by omega)]
  unfold grammarAt
  by_cases h0 : i = 0
  · subst i; simp [nextG,Nat.min_def]
  by_cases h1 : i = 1
  · subst i; simp [nextG,Nat.min_def,show 2 ≤ m + 2 by omega]
  by_cases hsmall : i < 6
  · have hnext : i + 1 ≤ 6 := by omega
    simp [nextG,show i ≤ m + 2 by omega,show i + 1 ≤ m + 2 by omega,
      Nat.min_eq_left (by omega : i ≤ 6),Nat.min_eq_left hnext,
      show ¬ i < 2 by omega,hsmall,show i < m + 2 by omega,
      show i + 1 ≠ 8 by omega]
  by_cases hgap : i < m + 2
  · simp [nextG,show i ≤ m + 2 by omega,show i + 1 ≤ m + 2 by omega,
      Nat.min_eq_right (by omega : 6 ≤ i),
      Nat.min_eq_right (by omega : 6 ≤ i + 1),show ¬ i < 2 by omega,hgap]
  · have he : i = m + 2 := by omega
    subst i
    simp [nextG,Nat.min_eq_right (by omega : 6 ≤ m + 2),
      show ¬ m + 2 < 2 by omega]

private theorem actual_reachable (m : Nat) (q : Nat → Nat → Nat) (hm : 4 ≤ m)
    (ha : ∀ j, j < 6 → Admissible (width (m + 3) j) (q j))
    (hc : ∀ j, j < 6 → carry (q j) (width (m + 3) j) = if j < 3 then 1 else 0)
    (hn : ∀ j, j < 6 → ∀ i, i < width (m + 3) (j + 1) →
      nextColumns (q j) (width (m + 3) j) i = q (j + 1) i)
    (hp : wordPrefix (q 6) (m + 4) = ZeroGapB.target m 11) :
    ∀ i, i ≤ m + 3 → OriginalReach (nodeAt m q i) := by
  intro i hi
  induction i with
  | zero =>
      have hzero : nodeAt m q 0 = initialNode := by
        unfold nodeAt initialNode
        rw [initial_actual (m + 3) q ha hc]
        rfl
      rw [hzero]
      exact OriginalReach.start
  | succ i ih =>
      have hb := (ha 0 (by decide)).2.2.1 i (by simp [width]; omega)
      obtain ⟨hg,ht⟩ := grammar_step (q 6) m i hm hp (by omega)
      exact OriginalReach.step (ih (by omega)) hb
        (actual_step (m + 3) q ha hn i (by omega)) hg ht

private theorem even_overflow_tail (k : Nat) (q r : Nat → Nat)
    (ha : Admissible (2 * k) q) (hc : carry q (2 * k) = 1)
    (hn : nextColumns q (2 * k) k = r k) :
    PhysicalTail (actualState (2 * k) q k) [] none [] (some (r k)) := by
  have ht : Terminal (actualState (2 * k) q k) none := by
    simpa only [inputCenter,show (2 * k) / 2 = k by omega,
      show (2 * k) % 2 = 0 by omega,if_true] using actual_terminal (2 * k) q ha
  have he : r k = 2 * (actualState (2 * k) q k).delay.toNat := by
    rw [← hn]
    simpa only [actualState,hc,Nat.one_ne_zero,if_false,Int.toNat,
      show 2 * k - k = k by omega] using even_center_overflow q k hc
  refine ⟨ht,?_,?_⟩
  · simp [terminalExtra]
  · simp only [terminalCenter,actualState,hc,Nat.one_ne_zero,if_false]
    simpa only [actualState,hc,Nat.one_ne_zero,if_false] using congrArg some he

private theorem odd_overflow_tail (k : Nat) (q r : Nat → Nat)
    (ha : Admissible (2 * k + 1) q) (hc : carry q (2 * k + 1) = 1)
    (hn : nextColumns q (2 * k + 1) k = r k) :
    PhysicalTail (actualState (2 * k + 1) q k) [] (some (q k)) [r k] none := by
  have ht : Terminal (actualState (2 * k + 1) q k) (some (q k)) := by
    simpa only [inputCenter,show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1) % 2 = 1 by omega,Nat.one_ne_zero,if_false] using
      actual_terminal (2 * k + 1) q ha
  have he := odd_center_overflow q k hc
  rw [hn] at he
  refine ⟨ht,?_,?_⟩
  · simp only [terminalExtra,actualState,hc,Nat.one_ne_zero,if_false,
      Option.map_some,Option.toList_some,Int.toNat,
      show 2 * k + 1 - k = k + 1 by omega]
    exact congrArg (fun z => [z]) he
  · simp [terminalCenter,actualState,hc]

private theorem odd_nongrowth_tail (k : Nat) (q r : Nat → Nat)
    (ha : Admissible (2 * k + 1) q) (hc : carry q (2 * k + 1) = 0)
    (hn : nextColumns q (2 * k + 1) k = r k) :
    PhysicalTail (actualState (2 * k + 1) q k) [] (some (q k)) [] (some (r k)) := by
  have ht : Terminal (actualState (2 * k + 1) q k) (some (q k)) := by
    simpa only [inputCenter,show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1) % 2 = 1 by omega,Nat.one_ne_zero,if_false] using
      actual_terminal (2 * k + 1) q ha
  have he := odd_center_no_overflow q k hc
  rw [hn] at he
  refine ⟨ht,?_,?_⟩
  · simp [terminalExtra,actualState,hc]
  · simp only [terminalCenter,actualState,hc,if_true,Option.map_some]
    exact congrArg some he

private theorem prepend_tail (s t : FState) (a b : Nat) (c d : Option Nat)
    (ys : List Nat) (ht : Transition s a t) (he : emit s a t.high = b)
    (hf : PhysicalTail t [] c ys d) : PhysicalTail s [a] c (b :: ys) d := by
  exact ⟨t,ys,ht,by rw [he],hf⟩

private theorem actual_flush (k : Nat) (q : Nat → Nat → Nat) (hk : 1 ≤ k)
    (ha : ∀ j, j < 6 → Admissible (width k j) (q j))
    (hc : ∀ j, j < 6 → carry (q j) (width k j) = if j < 3 then 1 else 0)
    (hn : ∀ j, j < 6 → ∀ i, i < width k (j + 1) →
      nextColumns (q j) (width k j) i = q (j + 1) i) :
    PhysicalFlush (portsAt k q k) [] none [q 6 k] (some (q 6 (k + 1))) := by
  have h0 : PhysicalTail (stateAt k q 0 k) [] none [] (some (q 1 k)) := by
    apply even_overflow_tail k (q 0) (q 1)
    · simpa only [width,Nat.min_eq_left (by decide : 0 ≤ 3),Nat.add_zero] using ha 0 (by decide)
    · simpa [width] using hc 0 (by decide)
    · simpa [width] using hn 0 (by decide) k (by simp [width]; omega)
  have h1 : PhysicalTail (stateAt k q 1 k) [] (some (q 1 k)) [q 2 k] none := by
    apply odd_overflow_tail k (q 1) (q 2)
    · simpa [width] using ha 1 (by decide)
    · simpa [width] using hc 1 (by decide)
    · simpa [width] using hn 1 (by decide) k (by simp [width]; omega)
  have ht (j : Nat) (hj : j < 6) (hj2 : 2 ≤ j)
      (c d : Option Nat) (hf : PhysicalTail (stateAt k q j (k + 1)) [] c [] d) :
      PhysicalTail (stateAt k q j k) [q j k] c [q (j + 1) k] d := by
    have hb : k < width k j / 2 := by unfold width; omega
    apply prepend_tail _ (stateAt k q j (k + 1)) _ _ _ _ []
    · exact actual_transition (width k j) (q j) (ha j hj) k hb
    · exact (actual_emit (width k j) (q j) (ha j hj) k hb).trans
        (hn j hj k (by unfold width; omega))
    · exact hf
  have hw2 : 2 * (k + 1) = width k 2 := by simp [width]; omega
  have h2end : PhysicalTail (stateAt k q 2 (k + 1)) [] none []
      (some (q 3 (k + 1))) := by
    have h := even_overflow_tail (k + 1) (q 2) (q 3)
      (by rw [hw2]; exact ha 2 (by decide))
      (by rw [hw2]; simpa using hc 2 (by decide))
      (by rw [hw2]; exact hn 2 (by decide) (k + 1) (by simp [width]; omega))
    simpa only [hw2,stateAt] using h
  have h2 := ht 2 (by decide) (by decide) none (some (q 3 (k + 1))) h2end
  have hnend (j : Nat) (hj : j < 6) (hj3 : 3 ≤ j) :
      PhysicalTail (stateAt k q j (k + 1)) [] (some (q j (k + 1))) []
        (some (q (j + 1) (k + 1))) := by
    have hw : 2 * (k + 1) + 1 = width k j := by unfold width; omega
    have h := odd_nongrowth_tail (k + 1) (q j) (q (j + 1))
      (by rw [hw]; exact ha j hj)
      (by rw [hw]; simpa only [if_neg (by omega : ¬ j < 3)] using hc j hj)
      (by rw [hw]; exact hn j hj (k + 1) (by unfold width; omega))
    simpa only [hw,stateAt] using h
  have h3 := ht 3 (by decide) (by decide) _ _ (hnend 3 (by decide) (by decide))
  have h4 := ht 4 (by decide) (by decide) _ _ (hnend 4 (by decide) (by decide))
  have h5 := ht 5 (by decide) (by decide) _ _ (hnend 5 (by decide) (by decide))
  exact ⟨[],some (q 1 k),h0,[q 2 k],none,h1,[q 3 k],some (q 3 (k + 1)),h2,
    [q 4 k],some (q 4 (k + 1)),h3,[q 5 k],some (q 5 (k + 1)),h4,
    [q 6 k],some (q 6 (k + 1)),h5,rfl,rfl⟩

/-- The accepted global criterion forces0 at the SAME odd canonical centre. -/
theorem centre_zero_of_overflow_palindrome (n k : Nat) (d : Nat → Nat)
    (hcan : Canonical n d (2 * k + 1))
    (hc : carry (columnSum d (2 * k + 1)) (2 * k + 1) = 1)
    (hp : Lychrel196.Palindrome (Lychrel196.step n)) :
    columnSum d (2 * k + 1) k = 0 := by
  have hstep : Lychrel196.Palindrome (Lychrel196.step (value d (2 * k + 1))) := by
    simpa only [hcan.2.2.2] using hp
  have hb := (step_palindrome_iff_overflow d (2 * k + 1) hcan.1
    hcan.2.1 hcan.2.2.1 hc).mp hstep
  have hbinary := hb.2 k (by omega)
  have ha := NormalizationBridge.canonical_admissible n d (2 * k + 1) hcan
  have heven := ha.2.2.2.2 k (by omega) (by omega)
  omega

/-- At exact delta-one width, the preceding six actual carry choices
cannot be1,1,1,0,0,0. No assertion of actual196 membership is used. -/
theorem actual_six_step_impossible (m : Nat) (q : Nat → Nat → Nat) (hm : 4 ≤ m)
    (ha : ∀ j, j < 6 → Admissible (width (m + 3) j) (q j))
    (hc : ∀ j, j < 6 → carry (q j) (width (m + 3) j) = if j < 3 then 1 else 0)
    (hn : ∀ j, j < 6 → ∀ i, i < width (m + 3) (j + 1) →
      nextColumns (q j) (width (m + 3) j) i = q (j + 1) i)
    (hp : wordPrefix (q 6) (m + 4) = ZeroGapB.target m 11)
    (hz : q 6 (m + 4) = 0) : False := by
  have hr := actual_reachable m q hm ha hc hn hp (m + 3) (by omega)
  have hf := actual_flush (m + 3) q (by omega) ha hc hn
  have hlast : q 6 (m + 3) = 11 := by
    simpa using target_letter (q 6) m (m + 3) hp (by omega)
  rw [hlast,show m + 3 + 1 = m + 4 by omega,hz] at hf
  exact original_no_close (nodeAt m q (m + 3)) hr [11] hf
    (by simp [nodeAt,grammarAt,grammarTail,nextG])

/-- Palindrome-producing application, retaining the SAME final canonical word. -/
theorem canonical_palindrome_six_step_impossible
    (m : Nat) (q : Nat → Nat → Nat) (hm : 4 ≤ m)
    (ha : ∀ j, j < 6 → Admissible (width (m + 3) j) (q j))
    (hc : ∀ j, j < 6 → carry (q j) (width (m + 3) j) = if j < 3 then 1 else 0)
    (hn : ∀ j, j < 6 → ∀ i, i < width (m + 3) (j + 1) →
      nextColumns (q j) (width (m + 3) j) i = q (j + 1) i)
    (hp : wordPrefix (q 6) (m + 4) = ZeroGapB.target m 11)
    (n : Nat) (d : Nat → Nat)
    (hcan : Canonical n d (2 * (m + 4) + 1))
    (hq : ∀ i, i < 2 * (m + 4) + 1 → q 6 i = columnSum d (2 * (m + 4) + 1) i)
    (hcarry : carry (columnSum d (2 * (m + 4) + 1)) (2 * (m + 4) + 1) = 1)
    (hpal : Lychrel196.Palindrome (Lychrel196.step n)) : False := by
  have hz := (hq (m + 4) (by omega)).trans
    (centre_zero_of_overflow_palindrome n (m + 4) d hcan hcarry hpal)
  exact actual_six_step_impossible m q hm ha hc hn hp hz

#print axioms centre_zero_of_overflow_palindrome
#print axioms actual_six_step_impossible
#print axioms canonical_palindrome_six_step_impossible

/-- Public aliases for later SAME-history consumers; original proofs are reused. -/
theorem exported_target_letter (q : Nat → Nat) (m i : Nat)
    (hp : wordPrefix q (m + 4) = ZeroGapB.target m 11)
    (hi : i < m + 4) :
    q i = if i < 2 then 11 else if i < m + 2 then 0 else 11 := by
  exact target_letter q m i hp hi

theorem exported_grammar_step (q : Nat → Nat) (m i : Nat) (hm : 4 ≤ m)
    (hp : wordPrefix q (m + 4) = ZeroGapB.target m 11) (hi : i < m + 3) :
    nextG (grammarAt m i) (q i) = some (grammarAt m (i + 1)) ∧
      grammarAt m (i + 1) ≠ 8 := by
  exact grammar_step q m i hm hp hi

theorem exported_even_overflow_tail (k : Nat) (q r : Nat → Nat)
    (ha : Admissible (2 * k) q) (hc : carry q (2 * k) = 1)
    (hn : nextColumns q (2 * k) k = r k) :
    PhysicalTail (actualState (2 * k) q k) [] none [] (some (r k)) := by
  exact even_overflow_tail k q r ha hc hn

theorem exported_odd_overflow_tail (k : Nat) (q r : Nat → Nat)
    (ha : Admissible (2 * k + 1) q) (hc : carry q (2 * k + 1) = 1)
    (hn : nextColumns q (2 * k + 1) k = r k) :
    PhysicalTail (actualState (2 * k + 1) q k) [] (some (q k)) [r k] none := by
  exact odd_overflow_tail k q r ha hc hn

theorem exported_odd_nongrowth_tail (k : Nat) (q r : Nat → Nat)
    (ha : Admissible (2 * k + 1) q) (hc : carry q (2 * k + 1) = 0)
    (hn : nextColumns q (2 * k + 1) k = r k) :
    PhysicalTail (actualState (2 * k + 1) q k) [] (some (q k)) [] (some (r k)) := by
  exact odd_nongrowth_tail k q r ha hc hn

theorem exported_prepend_tail (s t : FState) (a b : Nat) (c d : Option Nat)
    (ys : List Nat) (ht : Transition s a t) (he : emit s a t.high = b)
    (hf : PhysicalTail t [] c ys d) : PhysicalTail s [a] c (b :: ys) d := by
  exact prepend_tail s t a b c d ys ht he hf

end Direct196Overflow.DeltaOneTripleOverflow
