import P196.Direct196Overflow.ANongrowthEntry
import P196.Direct196Overflow.ForwardPrefix
import P196.Agent107FoldedTransducer.Agent107TransducerOutput
import P196.Agent124ForwardInvariant.A124W3Tree

/-! Parametric actual carry constraints for the remaining A zero prefix.
The same admissible row and its physical carry function are retained.
Only one lookup in the accepted FwdW3 data is used; no inverse census. -/
namespace Direct196Overflow.AZeroRunCarry
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth CarryHistory
open SevenColumnProjection Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem nongrowth_even_zero_ports
    (q : Nat → Nat) (L i v : Nat) (ha : Admissible L q) (hi : i < L)
    (hg : DecimalDigits.carry q L = 0)
    (hl : DecimalDigits.carry q i = 0)
    (hh : DecimalDigits.carry q (L - i) = 0)
    (he : nextColumns q L i = 2 * v) :
    q i = v ∧ DecimalDigits.carry q (i + 1) = 0 ∧
      DecimalDigits.carry q (L - 1 - i) = 0 := by
  have hp := folded_carry_transition q L i hi ha.2.2.2.1
  have ho := next_column_no_overflow q L i hi ha.2.2.2.1 hg
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1 - i) (by omega)
  simp only [hl, hh, he, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hp ho
  omega

/-- Emitting14,14 followed by n zeros forces a same-width source7,7
followed by those same n zeros, with its actual final carry zero. -/
theorem fourteens_zero_source (q : Nat → Nat) (L n : Nat)
    (ha : Admissible L q) (hfit : n + 2 ≤ L)
    (h0 : nextColumns q L 0 = 14)
    (h1 : nextColumns q L 1 = 14)
    (hz : ∀ j, j < n → nextColumns q L (j + 2) = 0) :
    DecimalDigits.carry q L = 0 ∧ q 0 = 7 ∧ q 1 = 7 ∧
      ∀ j, j < n → q (j + 2) = 0 := by
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hc1 : DecimalDigits.carry q 1 = q 0 / 10 := by
    simp only [DecimalDigits.carry, Nat.add_zero]
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hg : DecimalDigits.carry q L = 0 := by
    by_cases hg0 : DecimalDigits.carry q L = 0
    · exact hg0
    · have hg1 : DecimalDigits.carry q L = 1 := by omega
      have ho := next_column_overflow_outer q L ha.1 hg1
      rw [h0, hc1] at ho
      omega
  have hp0 := nongrowth_even_zero_ports q L 0 7 ha (by omega) hg hc0
    (by simpa only [Nat.sub_zero] using hg) h0
  have hp1 := nongrowth_even_zero_ports q L 1 7 ha (by omega) hg
    (by simpa only [Nat.zero_add] using hp0.2.1)
    (by simpa only [Nat.sub_zero] using hp0.2.2) h1
  have hports : ∀ j, j ≤ n →
      DecimalDigits.carry q (j + 2) = 0 ∧
      DecimalDigits.carry q (L - (j + 2)) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨by simpa using hp1.2.1, by
        simpa only [Nat.zero_add, show L - 1 - 1 = L - 2 by omega] using hp1.2.2⟩
    | succ j ih =>
      intro hj
      obtain ⟨hl,hh⟩ := ih (by omega)
      have hs := nongrowth_even_zero_ports q L (j + 2) 0 ha
        (by omega) hg hl hh (hz j (by omega))
      refine ⟨?_, ?_⟩
      · simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hs.2.1
      · simpa only [show L - 1 - (j + 2) = L - (j.succ + 2) by omega] using hs.2.2
  refine ⟨hg,hp0.1,hp1.1,?_⟩
  intro j hj
  obtain ⟨hl,hh⟩ := hports j (by omega)
  exact (nongrowth_even_zero_ports q L (j + 2) 0 ha
    (by omega) hg hl hh (hz j hj)).1

private theorem scalar_zero_prefix
    (a b c e1 e2 e3 : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18)
    (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (he3 : e3 ≤ 1)
    (hcarry0 : (a + e1) / 10 = 1)
    (hcarry1 : (b + e2) / 10 = e1)
    (hcarry2 : (c + e3) / 10 = e2)
    (houtput0 : a % 10 + 1 = 7)
    (houtput1 : (b + a / 10) % 10 + (a + e1) % 10 = 7)
    (houtput2 : (c + (b + a / 10) / 10) % 10 +
      (b + e2) % 10 = 0) :
    [a,b,c] = [16,0,0] ∨ [a,b,c] = [16,9,9] := by
  have ha16 : a = 16 := by omega
  subst a
  have hcases : e1 = 0 ∨ e1 = 1 := by omega
  rcases hcases with rfl | rfl
  · have hb0 : b = 0 := by omega
    subst b
    have hc0 : c = 0 := by omega
    subst c
    exact Or.inl rfl
  · have hb9 : b = 9 := by omega
    subst b
    have he21 : e2 = 1 := by omega
    subst e2
    have hc9 : c = 9 := by omega
    subst c
    exact Or.inr rfl

/-- Three original coherent overflow transitions emitting7,7,0 have
exactly these necessary source triples. -/
theorem three_transition_zero_prefix
    (a b c : Nat) (s1 s2 s3 : State)
    (h0 : Transition (initial 1) a s1)
    (h1 : Transition s1 b s2)
    (h2 : Transition s2 c s3)
    (ho0 : emit (initial 1) a s1.high = 7)
    (ho1 : emit s1 b s2.high = 7)
    (ho2 : emit s2 c s3.high = 0) :
    [a,b,c] = [16,0,0] ∨ [a,b,c] = [16,9,9] := by
  have hv1 : s1.overflow = 1 := by
    simpa only [nextState, initial] using
      congrArg State.overflow h0.2.2.2.2
  have hl1 : s1.low = a / 10 := by
    simpa only [nextState, initial, Nat.add_zero] using
      congrArg State.low h0.2.2.2.2
  have hd1 : s1.delay = Int.ofNat ((a + s1.high) % 10) := by
    simpa [nextState, initial] using
      congrArg State.delay h0.2.2.2.2
  have hv2 : s2.overflow = 1 := by
    simpa only [nextState, hv1] using
      congrArg State.overflow h1.2.2.2.2
  have hl2 : s2.low = (b + a / 10) / 10 := by
    simpa only [nextState, hl1] using
      congrArg State.low h1.2.2.2.2
  have hd2 : s2.delay = Int.ofNat ((b + s2.high) % 10) := by
    simpa [nextState, hv1] using
      congrArg State.delay h1.2.2.2.2
  have hh0 : (a + s1.high) / 10 = 1 := by
    simpa only [initial] using h0.2.2.2.1
  have he0 : a % 10 + 1 = 7 := by simpa [emit, initial] using ho0
  have he1 : (b + a / 10) % 10 + (a + s1.high) % 10 = 7 := by
    simpa [emit, hv1, hl1, hd1] using ho1
  have he2 : (c + (b + a / 10) / 10) % 10 +
      (b + s2.high) % 10 = 0 := by
    unfold emit at ho2
    rw [hv2, hl2, hd2] at ho2
    exact ho2
  exact scalar_zero_prefix a b c s1.high s2.high s3.high
    h0.1 h1.1 h2.1 h0.2.2.1 h1.2.2.1 h2.2.2.1
    hh0 h1.2.2.2.1 h2.2.2.2.1 he0 he1 he2

/-- Necessary source-prefix alternatives for the same admissible actual
overflowing row with six or more columns; all three transition ports are its actual carries. -/
theorem sevens_zero_initial_choices (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (hg : DecimalDigits.carry q L = 1)
    (h0 : nextColumns q L 0 = 7)
    (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 0) :
    wordPrefix q 3 = [16,0,0] ∨ wordPrefix q 3 = [16,9,9] := by
  have hinit : actualState L q 0 = initial 1 := by
    rw [actual_initial L q ha, hg]
  have ht0 := actual_transition L q ha 0 (by omega)
  rw [hinit] at ht0
  have ht1 := actual_transition L q ha 1 (by omega)
  have ht2 := actual_transition L q ha 2 (by omega)
  have he0 : emit (initial 1) (q 0) (actualState L q 1).high = 7 := by
    rw [← hinit]
    exact (actual_emit_overflow L q 0 (by omega) hg).trans h0
  have he1 : emit (actualState L q 1) (q 1) (actualState L q 2).high = 7 :=
    (actual_emit_overflow L q 1 (by omega) hg).trans h1
  have he2 : emit (actualState L q 2) (q 2) (actualState L q 3).high = 0 :=
    (actual_emit_overflow L q 2 (by omega) hg).trans h2
  have hh := three_transition_zero_prefix (q 0) (q 1) (q 2)
    (actualState L q 1) (actualState L q 2) (actualState L q 3)
    ht0 ht1 ht2 he0 he1 he2
  have hp : wordPrefix q 3 = [q 0,q 1,q 2] := by
    rw [wordPrefix_eq_range_map]
    rfl
  simpa only [hp] using hh

private theorem overflow_zero_nine_step
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi0 : 0 < i) (hi : i < L) (hg : DecimalDigits.carry q L = 1)
    (hqprev : q (i - 1) = 9)
    (hl : DecimalDigits.carry q i = 1)
    (hh : DecimalDigits.carry q (L - i) = 1)
    (he : nextColumns q L i = 0) :
    q i = 9 ∧ DecimalDigits.carry q (i + 1) = 1 ∧
      DecimalDigits.carry q (L - 1 - i) = 1 := by
  have hp := (folded_carry_transition q L (i - 1) (by omega) ha.2.2.2.1).2
  have hbefore : DecimalDigits.carry q (L - i + 1) = 1 := by
    simpa only [show L - (i - 1) = L - i + 1 by omega,
      show L - 1 - (i - 1) = L - i by omega, hqprev, hh] using hp
  have hout := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have hnext := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 (i + 1) (by omega)
  have hbr := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1 - i) (by omega)
  have hqi := ha.2.2.1 i hi
  simp only [he,hl,hh,hqprev,hbefore,Nat.zero_add] at hout hnext
  omega

/-- Once the actual zero-emitting overflow entrance uses source16,9,
every further emitted zero forces another9 on the SAME source row. -/
theorem nine_zero_run (q : Nat → Nat) (L n : Nat)
    (ha : Admissible L q) (hfit : n + 2 ≤ L)
    (hg : DecimalDigits.carry q L = 1)
    (hq0 : q 0 = 16) (hq1 : q 1 = 9)
    (h1 : nextColumns q L 1 = 7)
    (hz : ∀ j, j < n → nextColumns q L (j + 2) = 0) :
    ∀ j, j < n + 1 → q (j + 1) = 9 := by
  have hl1 : DecimalDigits.carry q 1 = 1 := by
    simp only [DecimalDigits.carry, hq0, Nat.add_zero]
  have hl2 : DecimalDigits.carry q 2 = 1 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = 1
    rw [hq1,hl1]
  have he := next_column_overflow_interior q L 1 (by decide)
    (by omega) ha.2.2.2.1 hg
  have hh1 : DecimalDigits.carry q (L - 1) = 1 := by
    simp only [Nat.reduceAdd,Nat.reduceSub,
      show L - 1 + 1 = L by omega,hg,hq0,hq1,hl1,hl2,h1] at he
    omega
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hh2 : DecimalDigits.carry q (L - 2) = 1 := by
    simp only [show L - 1 - 1 = L - 2 by omega,hq1,hh1] at hp1
    omega
  have hrun : ∀ j, j ≤ n → q (j + 1) = 9 ∧
      DecimalDigits.carry q (j + 2) = 1 ∧
      DecimalDigits.carry q (L - (j + 2)) = 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨by simpa using hq1,by simpa using hl2,by simpa using hh2⟩
    | succ j ih =>
      intro hj
      obtain ⟨hprev,hl,hh⟩ := ih (by omega)
      have hs := overflow_zero_nine_step q L (j + 2) ha
        (by omega) (by omega) hg
        (by simpa only [show j + 2 - 1 = j + 1 by omega] using hprev)
        hl hh (hz j (by omega))
      refine ⟨?_,?_,?_⟩
      · simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hs.1
      · simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hs.2.1
      · simpa only [show L - 1 - (j + 2) = L - (j.succ + 2) by omega] using hs.2.2
  intro j hj
  exact (hrun j (by omega)).1

/-- A single existing-data lookup removes the alternate1600 entrance.
Its absence does not by itself exclude the surviving1699 entrance. -/
theorem excluded_1600 :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [16,0,0]) = none := by
  decide +kernel

/-- Public reuse of the existing physical even-output zero-port lemma.
All source, width, and actual carry hypotheses are unchanged. -/
theorem nongrowth_even_zero_ports_public
    (q : Nat → Nat) (L i v : Nat) (ha : Admissible L q) (hi : i < L)
    (hg : DecimalDigits.carry q L = 0)
    (hl : DecimalDigits.carry q i = 0)
    (hh : DecimalDigits.carry q (L - i) = 0)
    (he : nextColumns q L i = 2 * v) :
    q i = v ∧ DecimalDigits.carry q (i + 1) = 0 ∧
      DecimalDigits.carry q (L - 1 - i) = 0 :=
  nongrowth_even_zero_ports q L i v ha hi hg hl hh he

#print axioms fourteens_zero_source
#print axioms three_transition_zero_prefix
#print axioms sevens_zero_initial_choices
#print axioms nine_zero_run
#print axioms excluded_1600
#print axioms nongrowth_even_zero_ports_public
end Direct196Overflow.AZeroRunCarry
