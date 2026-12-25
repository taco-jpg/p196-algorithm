import P196.Direct196Overflow.AZeroFullColumns

/-!
An original growing transition emitting9 complements its internal balance.
The balance is delay+low-high, expressed without natural subtraction.
For balances1..8 the input9 wrap cannot occur, so both quotient carries
agree and the next balance is9-B. The physical wrapper retains one actual
row and its literal nextColumns coefficient, at any original full column.
-/
namespace Direct196Overflow.AZeroNineBalance
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
set_option autoImplicit false
set_option Elab.async false

/-- The same original growing step preserves a complementary balance.
No independent current or next carry is chosen. -/
theorem growth_nine_complements_balance
    (s t : State) (a B : Nat)
    (ht : Transition s a t)
    (he : emit s a t.high = 9)
    (hg : s.overflow = 1) (hl : s.low ≤ 1)
    (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hbalance : s.delay.toNat+s.low = B+s.high) :
    a+B = 9+9*s.high ∧ t.low = s.high ∧
      t.delay.toNat+t.low+B = 9+t.high := by
  have ha := ht.1
  have hb := ht.2.2.1
  have hquot := ht.2.2.2.1
  have hh : s.high ≤ 1 := by omega
  have hem : (a+s.low)%10+s.delay.toNat = 9 := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he
  have hnotnine : a ≠ 9 := by
    intro h9
    have hlo : s.low = 0 ∨ s.low = 1 := by omega
    rcases hlo with hl0 | hl1
    · rw [h9,hl0] at hem
      simp only [Nat.reduceAdd,Nat.reduceMod] at hem
      omega
    · rw [h9,hl1] at hem
      simp only [Nat.reduceAdd,Nat.reduceMod] at hem
      omega
  have hlowquot : (a+s.low)/10 = s.high := by
    by_cases hsmall : a ≤ 8
    · have hleft : (a+s.low)/10 = 0 := by omega
      have hright : s.high = 0 := by omega
      omega
    · have hlarge : 10 ≤ a := by omega
      have hleft : (a+s.low)/10 = 1 := by omega
      have hright : s.high = 1 := by omega
      omega
  have hnextlow : t.low = s.high := by
    have hx := congrArg State.low ht.2.2.2.2
    have hy : t.low = (a+s.low)/10 := by
      simpa only [nextState] using hx
    exact hy.trans hlowquot
  have hnextdelay : t.delay.toNat = (a+t.high)%10 := by
    have hx := congrArg (fun u : State => u.delay.toNat) ht.2.2.2.2
    simpa [nextState,hg] using hx
  have hsumLow := Nat.mod_add_div (a+s.low) 10
  have hsumHigh := Nat.mod_add_div (a+t.high) 10
  rw [hlowquot] at hsumLow
  rw [hquot] at hsumHigh
  have hinput : a+B = 9+9*s.high := by omega
  exact ⟨hinput,hnextlow,by omega⟩

/-- The complementary balance on the same actual source row, using
its actual nextColumns coefficient9 and the original full-column laws. -/
theorem actual_growth_nine_complements_balance
    (q : Nat → Nat) (L j B : Nat)
    (ha : Admissible L q) (hj : j < L)
    (hg : (actualState L q j).overflow = 1)
    (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hbalance : (actualState L q j).delay.toNat+
      (actualState L q j).low = B+(actualState L q j).high)
    (hnine : nextColumns q L j = 9) :
    q j+B = 9+9*(actualState L q j).high ∧
      (actualState L q (j+1)).low = (actualState L q j).high ∧
      (actualState L q (j+1)).delay.toNat+
        (actualState L q (j+1)).low+B =
        9+(actualState L q (j+1)).high := by
  have hl : (actualState L q j).low ≤ 1 := by
    simpa only [actualState] using
      carry_bounded q L ha.2.2.1 j (by omega)
  exact growth_nine_complements_balance
    (actualState L q j) (actualState L q (j+1)) (q j) B
    (actual_transition_full L q ha j hj)
    ((actual_emit_full L q ha j hj).trans hnine)
    hg hl hB hB8 hbalance

/-- On the inclusive output interval [B,B+9], the two original
quotient carries agree. Both coherent input9 boundary cases are retained. -/
theorem bounded_output_balance
    (q b lo hi d B y : Nat)
    (hq : q ≤ 18) (hb : b ≤ 1) (hl : lo ≤ 1)
    (hquot : (q+b)/10 = hi)
    (hbalance : d+lo = B+hi)
    (hem : (q+lo)%10+d = y)
    (hBy : B ≤ y) (hyB : y ≤ B+9) :
    (q+lo)/10 = hi ∧ (q+b)%10+(q+lo)/10+B = y+b := by
  have hlowquot : (q+lo)/10 = hi := by
    by_cases h9 : q = 9
    · have hlcases : lo = 0 ∨ lo = 1 := by omega
      have hbcases : b = 0 ∨ b = 1 := by omega
      rcases hlcases with hl' | hl' <;> rcases hbcases with hb' | hb'
      all_goals
        simp only [h9,hl',hb',Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          at hquot hem ⊢
        omega
    · by_cases hsmall : q ≤ 8
      · have hleft : (q+lo)/10 = 0 := by omega
        have hright : hi = 0 := by omega
        omega
      · have hlarge : 10 ≤ q := by omega
        have hleft : (q+lo)/10 = 1 := by omega
        have hright : hi = 1 := by omega
        omega
  have hlow := Nat.mod_add_div (q+lo) 10
  have hhigh := Nat.mod_add_div (q+b) 10
  rw [hlowquot] at hlow
  rw [hquot] at hhigh
  refine ⟨hlowquot,?_⟩
  rw [hlowquot]
  omega

#print axioms growth_nine_complements_balance
#print axioms actual_growth_nine_complements_balance
#print axioms bounded_output_balance
end Direct196Overflow.AZeroNineBalance
