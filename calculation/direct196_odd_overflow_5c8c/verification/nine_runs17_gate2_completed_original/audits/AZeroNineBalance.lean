import P196.Direct196Overflow.AZeroNineBalance

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : State) (a B : Nat)
    (_ht : Transition s a t)
    (_he : emit s a t.high = 9)
    (_hg : s.overflow = 1) (_hl : s.low ≤ 1)
    (_hB : 1 ≤ B) (_hB8 : B ≤ 8)
    (_hbalance : s.delay.toNat+s.low = B+s.high), a+B = 9+9*s.high ∧ t.low = s.high ∧
      t.delay.toNat+t.low+B = 9+t.high :=
  @Direct196Overflow.AZeroNineBalance.growth_nine_complements_balance

example : ∀ (q : Nat → Nat) (L j B : Nat)
    (_ha : Admissible L q) (_hj : j < L)
    (_hg : (actualState L q j).overflow = 1)
    (_hB : 1 ≤ B) (_hB8 : B ≤ 8)
    (_hbalance : (actualState L q j).delay.toNat+
      (actualState L q j).low = B+(actualState L q j).high)
    (_hnine : nextColumns q L j = 9), q j+B = 9+9*(actualState L q j).high ∧
      (actualState L q (j+1)).low = (actualState L q j).high ∧
      (actualState L q (j+1)).delay.toNat+
        (actualState L q (j+1)).low+B =
        9+(actualState L q (j+1)).high :=
  @Direct196Overflow.AZeroNineBalance.actual_growth_nine_complements_balance

#print axioms Direct196Overflow.AZeroNineBalance.growth_nine_complements_balance
#print axioms Direct196Overflow.AZeroNineBalance.actual_growth_nine_complements_balance

example : ∀ (q b lo hi d B y : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (_hl : lo ≤ 1)
    (_hquot : (q+b)/10 = hi)
    (_hbalance : d+lo = B+hi)
    (_hem : (q+lo)%10+d = y)
    (_hBy : B ≤ y) (_hyB : y ≤ B+9), (q+lo)/10 = hi ∧ (q+b)%10+(q+lo)/10+B = y+b :=
  @Direct196Overflow.AZeroNineBalance.bounded_output_balance

#print axioms Direct196Overflow.AZeroNineBalance.bounded_output_balance
