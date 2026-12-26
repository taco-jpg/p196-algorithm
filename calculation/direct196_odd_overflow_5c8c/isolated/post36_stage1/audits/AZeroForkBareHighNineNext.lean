import P196.Direct196Overflow.AZeroForkBareHighNineNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow
open Direct196Overflow.AZeroAbsorbingLow
open Direct196Overflow.AZeroForkBareHighNine
open Direct196Overflow.AZeroForkBareHighNineNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u : Nat → State) (a b : Nat → Nat) (phi : Nat)
    (_hphi : phi ≤ 1)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighNineFollower s phi)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hg9 : a 7 = 9),
    (s 6).high = 1 ∧ ForkBareHighNineNextColumn s a ∧
    ForkBareHighNineNextFollower t ∧ (t 1).low = (s 1).high :=
  @Direct196Overflow.AZeroForkBareHighNineNext.fork_bare_high_nine_first_nine_two_columns
#print axioms Direct196Overflow.AZeroForkBareHighNineNext.fork_bare_high_nine_first_nine_two_columns

example : ∀ (s t u : Nat → State) (a b : Nat → Nat) (phi : Nat)
    (_hphi : phi ≤ 1)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : ForkBareHighNineFollower s phi)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    LowTrapped (t 6) (t 7) ∨
    ((s 6).high = 1 ∧ ForkBareHighNineNextColumn s a ∧
    ForkBareHighNineNextFollower t ∧ (t 1).low = (s 1).high) :=
  @Direct196Overflow.AZeroForkBareHighNineNext.fork_bare_high_nine_two_columns
#print axioms Direct196Overflow.AZeroForkBareHighNineNext.fork_bare_high_nine_two_columns

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j phi : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidthHG : W 7 = W 6+1)
    (_hs : ForkBareHighNineFollower (fun r => actualState (W r) (q r) j) phi)
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    (actualState (W 6) (q 6) j).high = 1 ∧
    ForkBareHighNineNextColumn
      (fun r => actualState (W r) (q r) j) (fun r => q r j) ∧
    ForkBareHighNineNextFollower
      (fun r => actualState (W r) (q r) (j+1)) ∧
    (actualState (W 1) (q 1) (j+1)).low =
      (actualState (W 1) (q 1) j).high :=
  @Direct196Overflow.AZeroForkBareHighNineNext.physical_fork_bare_high_nine_two_columns
#print axioms Direct196Overflow.AZeroForkBareHighNineNext.physical_fork_bare_high_nine_two_columns

example : ∀ (p l k j i p' l' k' j' i' : State) (a b c d e : Nat)
    (_hp : Transition p a p') (_hl : Transition l b l')
    (_hk : Transition k c k') (_hj : Transition j d j')
    (_hi : Transition i e i')
    (_hpl : emit p a p'.high = b) (_hlk : emit l b l'.high = c)
    (_hkj : emit k c k'.high = d) (_hji : emit j d j'.high = e)
    (_pg : p.overflow = 1) (_pd : p.delay.toNat ≤ 4)
    (_lg : l.overflow = 0) (_ll : l.low = 0) (_lh : l.high = 1)
    (_kg : k.overflow = 0) (_kl : k.low = 1) (_kh : k.high = 1)
    (_jg : j.overflow = 0) (_jl : j.low ≤ 1) (_ih : i.high = 1), False :=
  @Direct196Overflow.AZeroForkBareHighNineNext.small_delay_upper_high_I_impossible
#print axioms Direct196Overflow.AZeroForkBareHighNineNext.small_delay_upper_high_I_impossible
