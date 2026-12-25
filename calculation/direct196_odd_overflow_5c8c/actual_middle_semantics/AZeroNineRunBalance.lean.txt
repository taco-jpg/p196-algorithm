import P196.Direct196Overflow.AZeroNineRunExit
import P196.Direct196Overflow.AZeroNineBalance

/-!
A first non9 exit in one actual output row retains the complementary
balance of its SAME actual growing predecessor. Only the original full
nextColumns map is used. The exact exit room is2*k<=L; the exit can be
the predecessor's centre. This does not classify the remaining exits.
-/
namespace Direct196Overflow.AZeroNineRunBalance
open FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroNineRunExit
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

theorem actual_first_non_nine_exit_with_balance
    (q Q : Nat → Nat) (L j B : Nat)
    (ha : Admissible L q) (hA : Admissible (L+1) Q)
    (hcols : ∀ i, i < L+1 → Q i = nextColumns q L i)
    (hg : DecimalDigits.carry q L = 1)
    (hroom : 2*j ≤ L)
    (hl : (actualState (L+1) Q j).low = 1)
    (hh : (actualState (L+1) Q j).high = 0)
    (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hbalance : (actualState L q j).delay.toNat+
      (actualState L q j).low = B+(actualState L q j).high) :
    ∃ k b, j ≤ k ∧ 2*k ≤ L ∧
      (actualState (L+1) Q k).low = 1 ∧
      (actualState (L+1) Q k).high = 0 ∧ Q k ≠ 9 ∧
      (∀ i, j ≤ i → i < k → Q i = 9) ∧
      (b = B ∨ b+B = 9) ∧ 1 ≤ b ∧ b ≤ 8 ∧
      (actualState L q k).delay.toNat+
        (actualState L q k).low = b+(actualState L q k).high := by
  obtain ⟨k,hjk,hkr,hkl,hkh,hneq,hprefix⟩ :=
    actual_first_non_nine_exit Q (L+1) j hA (by omega) hl hh
  have hseq : ∀ n, j+n ≤ k → ∃ b,
      (b = B ∨ b+B = 9) ∧ 1 ≤ b ∧ b ≤ 8 ∧
      (actualState L q (j+n)).delay.toNat+
        (actualState L q (j+n)).low =
          b+(actualState L q (j+n)).high := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨B,Or.inl rfl,hB,hB8,by simpa only [Nat.add_zero] using hbalance⟩
    | succ n ih =>
      intro hnk
      obtain ⟨b,hbc,hb1,hb8,hbal⟩ := ih (by omega)
      have hfit : j+n < L := by omega
      have hnine : nextColumns q L (j+n) = 9 :=
        (hcols (j+n) (by omega)).symm.trans
          (hprefix (j+n) (by omega) (by omega))
      have hg' : (actualState L q (j+n)).overflow = 1 := by
        simpa only [actualState] using hg
      have hstep := actual_growth_nine_complements_balance
        q L (j+n) b ha hfit hg' hb1 hb8 hbal hnine
      have hcase : 9-b = B ∨ (9-b)+B = 9 := by
        rcases hbc with heq | heq
        · right
          omega
        · left
          omega
      have hnext :
          (actualState L q ((j+n)+1)).delay.toNat+
            (actualState L q ((j+n)+1)).low =
              (9-b)+(actualState L q ((j+n)+1)).high := by
        have hx := hstep.2.2
        omega
      refine ⟨9-b,hcase,by omega,by omega,?_⟩
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hnext
  obtain ⟨b,hbc,hb1,hb8,hbal⟩ := hseq (k-j) (by omega)
  have heq : j+(k-j) = k := by omega
  rw [heq] at hbal
  exact ⟨k,b,hjk,by omega,hkl,hkh,hneq,hprefix,hbc,hb1,hb8,hbal⟩

#print axioms actual_first_non_nine_exit_with_balance
end Direct196Overflow.AZeroNineRunBalance
