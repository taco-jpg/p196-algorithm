import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Whole nongrowing output prefix [10,9,11] forces the same complete
predecessor prefix [5,4,15]. No fourth or fifth column is specified.
Nongrowth remains an explicit raw premise; a separate canonical consumer
uses the accepted actual-orbit nongrowth supplier. -/
namespace P196.Direct196Nongrowth.TenNineElevenFirstThreeInverse
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

private theorem fringe_carries (p : Nat → Nat) (N i : Nat)
    (hp : Admissible N p) (hi : i < N) :
    carry p (i+1) = (p i + carry p i) / 10 ∧
      backCarry p N i = (p i + backCarry p N (i+1)) / 10 := by
  have hIndex : N-1-i = N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    folded_carry_transition p N i hi hp.2.2.2.1

private theorem nongrowing_equation (p : Nat → Nat) (N i : Nat)
    (hp : Admissible N p) (hi : i < N) (hZero : carry p N=0) :
    nextColumns p N i + 10 * (carry p (i+1) + backCarry p N i) =
      2 * p i + carry p i + backCarry p N (i+1) := by
  have hIndex : N-1-i = N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    next_column_no_overflow p N i hi hp.2.2.2.1 hZero

private theorem column_nine (x c b : Nat) (hb : b ≤ 1)
    (hl : c=x/10) (_hr : 0=(x+b)/10)
    (he : 9+10*c=2*x+b) : x=4 ∧ c=0 ∧ b=1 := by omega

private theorem column_eleven (x c b : Nat) (hb : b ≤ 1)
    (hl : c=x/10) (hr : 1=(x+b)/10)
    (he : 11+10*(c+1)=2*x+b) : x=15 ∧ c=1 ∧ b=1 := by omega

/-- Same complete source and actual carries; width is derived from
admissibility and the three output coefficients. -/
theorem raw_nongrowing_ten_nine_eleven_inverse (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hZero : carry p N=0)
    (hWord : Prefix (nextColumns p N) (nextWidth p N) 10 9 11) :
    Prefix p N 5 4 15 ∧
      carry p 1=0 ∧ carry p 2=0 ∧ carry p 3=1 ∧
      backCarry p N 1=0 ∧ backCarry p N 2=1 ∧ backCarry p N 3=1 := by
  have hN4 := input_width_ge_four p N 10 9 11 hp hWord (by decide) (by decide)
  have hi (i : Nat) (h : i < 3) : i < N := by omega
  have hBit (i : Nat) : backCarry p N i ≤ 1 := backCarry_bounded p N i hp.2.2.1
  obtain ⟨p0,c1,b1raw⟩ := even_no_overflow_inverse p N 0 5 hp hp.1 hZero rfl
    (by simpa only [Nat.sub_zero] using hZero) hWord.2.1
  have b1 : backCarry p N 1=0 := by
    simpa only [backCarry,Nat.sub_zero] using b1raw
  obtain ⟨f1,g1⟩ := fringe_carries p N 1 hp (hi 1 (by decide))
  have e1 := nongrowing_equation p N 1 hp (hi 1 (by decide)) hZero
  obtain ⟨p1,c2,b2⟩ := column_nine (p 1) (carry p 2) (backCarry p N 2)
    (hBit 2)
    (by simpa only [c1,Nat.add_zero] using f1)
    (by simpa only [b1] using g1)
    (by simpa only [hWord.2.2.1,c1,b1,Nat.add_zero] using e1)
  obtain ⟨f2,g2⟩ := fringe_carries p N 2 hp (hi 2 (by decide))
  have e2 := nongrowing_equation p N 2 hp (hi 2 (by decide)) hZero
  obtain ⟨p2,c3,b3⟩ := column_eleven (p 2) (carry p 3) (backCarry p N 3)
    (hBit 3)
    (by simpa only [c2,Nat.add_zero] using f2)
    (by simpa only [b2] using g2)
    (by simpa only [hWord.2.2.2,c2,b2,Nat.add_zero] using e2)
  exact ⟨⟨by omega,p0,p1,p2⟩,c1,c2,c3,b1,b2,b3⟩

#print axioms raw_nongrowing_ten_nine_eleven_inverse
end P196.Direct196Nongrowth.TenNineElevenFirstThreeInverse
