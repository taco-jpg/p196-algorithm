import P196.Foundations.LychrelDigitSums

namespace P196.Research.ComplementaryFutureNineStep
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem zero_current (b c z : Nat) (hb : b≤1) (hc : c≤1)
    (hz : z=9+(9+b)%10) (hd : (z+1)%10+(z+c)%10≤9) : b=1 ∧ z=9 := by
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with rfl | rfl <;> rcases cs with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hz <;> subst z <;> omega

private theorem finite_zero : ∀ (q : Fin 10) (b c : Fin 2),
    let y := (q.val+1)%10+9
    let z := y%10+(y+b.val)%10
    (y+b.val)/10=1 → (z+1)%10+(z+c.val)%10≤9 → q.val≠3 ∧ q.val≠8 := by decide

private theorem zero_next_filter (q b c y z : Nat)
    (hq : q≤9) (hb : b≤1) (hc : c≤1)
    (hy : y=(q+1)%10+9) (hz : z=y%10+(y+b)%10)
    (hh : (y+b)/10=1) (hd : (z+1)%10+(z+c)%10≤9) : q≠3 ∧ q≠8 := by
  subst y z
  exact finite_zero ⟨q,Nat.lt_succ_of_le hq⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ hh hd

private theorem finite_one : ∀ (q : Fin 19) (b c : Fin 2),
    let y := (q.val+1)%10
    let z := y%10+(y+b.val)%10
    9≤q.val → z%10+(z+c.val)%10≤9 → q.val≠12 ∧ q.val≠17 := by decide

private theorem one_next_filter (q b c y z : Nat)
    (hq : q≤18) (hl : 9≤q) (hb : b≤1) (hc : c≤1)
    (hy : y=(q+1)%10) (hz : z=y%10+(y+b)%10)
    (hd : z%10+(z+c)%10≤9) : q≠12 ∧ q≠17 := by
  subst y z
  exact finite_one ⟨q,Nat.lt_succ_of_le hq⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ hl hd


#print axioms finite_zero
#print axioms finite_one
end P196.Research.ComplementaryFutureNineStep
