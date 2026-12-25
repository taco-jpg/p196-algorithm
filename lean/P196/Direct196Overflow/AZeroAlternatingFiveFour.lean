import P196.Direct196Overflow.AZeroFullColumns

/-!
A growing original row cannot emit thirteen coefficients alternating5,4.
One lookahead excludes both carry-mismatch cases at the input9 boundary.
The resulting integer balance falls by1 over each (5,4) pair.

This gives a conditional incoming-row obstruction for the fixed local
SevenRetained loop. Growth of that incoming row is an explicit premise;
it is not inferred from the later P..E profile. The physical theorem uses
full-column fits only and introduces no folded-centre assumption.
-/
namespace Direct196Overflow.AZeroAlternatingFiveFour
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
set_option autoImplicit false
set_option Elab.async false

private def balance (s : State) : Int :=
  (s.delay.toNat : Int)+(s.low : Int)-(s.high : Int)

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_growth (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  change t.delay.toNat =
    (if s.overflow = 0 then (-1 : Int)
      else Int.ofNat ((q+t.high)%10)).toNat at hx
  rw [hg] at hx
  change t.delay.toNat = (q+t.high)%10 at hx
  exact hx

private theorem small_carry_match (q lo b d : Nat)
    (hq : q ≤ 18) (hl : lo ≤ 1) (hb : b ≤ 1)
    (hy : (q+lo)%10+d ≤ 5) (hd : (q+b)%10 ≤ 5) :
    (q+lo)/10 = (q+b)/10 := by
  by_cases h9 : q = 9
  · have lo1 : lo = 1 := by
      by_cases hz : lo = 0
      · simp only [h9,hz,Nat.add_zero,(show (9 : Nat) % 10 = 9 by decide)] at hy
        omega
      · omega
    have b1 : b = 1 := by
      by_cases hz : b = 0
      · simp only [h9,hz,Nat.add_zero,(show (9 : Nat) % 10 = 9 by decide)] at hd
        omega
      · omega
    simp only [lo1,b1]
  · by_cases hlt : q < 9
    · have hql : q+lo < 10 := by omega
      have hqb : q+b < 10 := by omega
      rw [Nat.div_eq_of_lt hql,Nat.div_eq_of_lt hqb]
    · have hql : (q+lo)/10 = 1 := by omega
      have hqb : (q+b)/10 = 1 := by omega
      rw [hql,hqb]

/-- The next small output supplies the bound on the current successor delay. -/
private theorem small_output_balance
    (s t : State) (q y : Nat) (ht : Transition s q t)
    (hg : s.overflow = 1) (hl : s.low ≤ 1)
    (he : emit s q t.high = y) (hy : y ≤ 5)
    (hd : t.delay.toNat ≤ 5) :
    0 ≤ balance t ∧ balance s+balance t = (y : Int) := by
  have heq : (q+s.low)%10+s.delay.toNat = y := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he
  have td := next_delay s t q ht hg
  have tl := next_low s t q ht
  have tq := ht.2.2.2.1
  have hb := ht.2.2.1
  have cm := small_carry_match q s.low t.high s.delay.toNat ht.1 hl hb
    (by omega) (by omega)
  have meet : t.low = s.high := by omega
  have ml := Nat.mod_add_div (q+s.low) 10
  have mh := Nat.mod_add_div (q+t.high) 10
  rw [← tl,meet] at ml
  rw [tq,← td] at mh
  have hnonneg : t.high ≤ t.delay.toNat+t.low := by
    by_cases hz : s.high = 0
    · omega
    · omega
  have hsum :
      t.delay.toNat+t.low+s.delay.toNat+s.low = y+t.high+s.high := by
    omega
  constructor
  · unfold balance
    omega
  · unfold balance
    omega

/-- Thirteen shared original columns cannot emit the literal alternating
sequence5,4,...,5 from a growing row with an initial carry bit. -/
theorem growing_row_cannot_emit_thirteen_alternating_five_four
    (s : Nat → State) (q : Nat → Nat)
    (ht : ∀ i, i < 13 → Transition (s i) (q i) (s (i+1)))
    (hg : (s 0).overflow = 1) (hl : (s 0).low ≤ 1)
    (he : ∀ i, i < 13 →
      emit (s i) (q i) (s (i+1)).high =
        if i%2 = 0 then 5 else 4) : False := by
  have ports : ∀ i, i ≤ 13 → (s i).overflow = 1 ∧ (s i).low ≤ 1 := by
    intro i
    induction i with
    | zero =>
      intro _hi
      exact ⟨hg,hl⟩
    | succ i ih =>
      intro hi
      obtain ⟨gi,li⟩ := ih (by omega)
      have tr := ht i (by omega)
      refine ⟨(next_growth _ _ _ tr).trans gi,?_⟩
      have ni := next_low _ _ _ tr
      have qi := tr.1
      change (s (i+1)).low ≤ 1
      omega
  have output_bound : ∀ i, i < 13 →
      emit (s i) (q i) (s (i+1)).high ≤ 5 := by
    intro i hi
    rw [he i hi]
    split <;> decide
  have steps : ∀ i, i < 12 →
      0 ≤ balance (s (i+1)) ∧
      balance (s i)+balance (s (i+1)) =
        ((if i%2 = 0 then 5 else 4 : Nat) : Int) := by
    intro i hi
    have pi := ports i (by omega)
    have pn := ports (i+1) (by omega)
    have small := output_bound (i+1) (by omega)
    have nd : (s (i+1)).delay.toNat ≤ 5 := by
      have hn : (q (i+1)+(s (i+1)).low)%10+
          (s (i+1)).delay.toNat ≤ 5 := by
        simpa only [emit,pn.1,Nat.one_ne_zero,if_false] using small
      omega
    apply small_output_balance (s i) (s (i+1)) (q i)
      (if i%2 = 0 then 5 else 4) (ht i (by omega)) pi.1 pi.2
      (he i (by omega)) ?_ nd
    split <;> decide
  have first := steps 0 (by decide)
  have first_nonnegative := first.1
  change 0 ≤ balance (s 1) at first_nonnegative
  have first_sum := first.2
  change balance (s 0)+balance (s 1) = (5 : Int) at first_sum
  have start_bound : balance (s 0) ≤ 5 := by omega
  have pair : ∀ k, k < 6 →
      balance (s (2*k+2))+1 = balance (s (2*k)) := by
    intro k hk
    have ev := (steps (2*k) (by omega)).2
    have od := (steps (2*k+1) (by omega)).2
    have hm0 : (2*k)%2 = 0 := by omega
    have hm1 : (2*k+1)%2 ≠ 0 := by omega
    rw [if_pos hm0] at ev
    rw [if_neg hm1] at od
    have hi : (2*k+1)+1 = 2*k+2 := by omega
    rw [hi] at od
    omega
  have accumulated : ∀ k, k ≤ 6 →
      balance (s (2*k))+(k : Int) = balance (s 0) := by
    intro k
    induction k with
    | zero =>
      intro _hk
      change balance (s 0)+(0 : Int) = balance (s 0)
      omega
    | succ k ih =>
      intro hk
      have previous := ih (by omega)
      have drop := pair k (by omega)
      have hi : 2*(k+1) = 2*k+2 := by omega
      change balance (s (2*(k+1)))+((k+1 : Nat) : Int) = balance (s 0)
      rw [hi]
      omega
  have final_sum := accumulated 6 (by decide)
  change balance (s 12)+(6 : Int) = balance (s 0) at final_sum
  have final_nonnegative := (steps 11 (by decide)).1
  change 0 ≤ balance (s 12) at final_nonnegative
  omega

/-- The exact successor of a growing admissible original row cannot have
this thirteen-column alternating interval. All consumed columns are inside
the source width; the interval need not lie before its folded centre. -/
theorem physical_growing_successor_cannot_alternate_five_four
    (L : Nat) (q : Nat → Nat) (j : Nat)
    (ha : Admissible L q) (hfit : j+12 < L)
    (hg : DecimalDigits.carry q L = 1)
    (hp : ∀ i, i < 13 →
      nextColumns q L (j+i) = if i%2 = 0 then 5 else 4) : False := by
  apply growing_row_cannot_emit_thirteen_alternating_five_four
    (fun i => actualState L q (j+i)) (fun i => q (j+i))
  · intro i hi
    have hnext : j+(i+1) = (j+i)+1 := by omega
    simpa only [hnext] using
      actual_transition_full L q ha (j+i) (by omega)
  · simpa only [actualState] using hg
  · simpa only [actualState,Nat.add_zero] using
      carry_bounded q L ha.2.2.1 j (by omega)
  · intro i hi
    have hnext : j+(i+1) = (j+i)+1 := by omega
    simpa only [hnext] using
      (actual_emit_full L q ha (j+i) (by omega)).trans (hp i hi)

#print axioms growing_row_cannot_emit_thirteen_alternating_five_four
#print axioms physical_growing_successor_cannot_alternate_five_four
end Direct196Overflow.AZeroAlternatingFiveFour
