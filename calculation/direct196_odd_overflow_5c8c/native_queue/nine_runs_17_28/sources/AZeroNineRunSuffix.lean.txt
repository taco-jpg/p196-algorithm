import P196.Direct196Overflow.AZeroNineRunBalance
import P196.Direct196Overflow.AZeroBalanceFiveExit

/-!
The same physical H/G/F/E/D rows carry their original suffix ports
to the first non9 G coefficient. The imported balance-five exclusion
then forces balance4 at that actual exit. No balance4 exit is excluded.
-/
namespace Direct196Overflow.AZeroNineRunSuffix
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineRunBalance
open Direct196Overflow.AZeroBalanceFiveExit
set_option autoImplicit false
set_option Elab.async false

def TailPorts (W : Nat → Nat) (q : Nat → Nat → Nat) (i : Nat) : Prop :=
  ((actualState (W 7) (q 7) i).overflow = 0 ∧
    (actualState (W 7) (q 7) i).low = 1 ∧
    (actualState (W 7) (q 7) i).high = 0) ∧
  ((actualState (W 8) (q 8) i).overflow = 1 ∧
    (actualState (W 8) (q 8) i).low = 1 ∧
    (actualState (W 8) (q 8) i).high = 1 ∧
    (actualState (W 8) (q 8) i).delay.toNat = 0) ∧
  ((actualState (W 9) (q 9) i).overflow = 0 ∧
    (actualState (W 9) (q 9) i).low = 0 ∧
    (actualState (W 9) (q 9) i).high = 0)

theorem actual_first_non_nine_exit_balance_four
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hwidth : W 7 = W 6+1)
    (hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (hsize : 3 ≤ W 6)
    (hroom : 2*j ≤ W 6)
    (hg : (actualState (W 6) (q 6) j).overflow = 1)
    (hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        4+(actualState (W 6) (q 6) j).high)
    (htail : TailPorts W q j)
    (hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11) :
    ∃ k, j ≤ k ∧ 2*k ≤ W 6 ∧ q 7 k ≠ 9 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          4+(actualState (W 6) (q 6) k).high := by
  have hAg : Admissible (W 6+1) (q 7) := by
    rw [← hwidth]
    exact ha 7 (by decide)
  have hcg : ∀ i, i < W 6+1 →
      q 7 i = nextColumns (q 6) (W 6) i := by
    intro i hi
    exact hcols 6 (by decide) i (by simpa only [Nat.reduceAdd,hwidth] using hi)
  have hgl : (actualState (W 6+1) (q 7) j).low = 1 := by
    rw [← hwidth]
    exact htail.1.2.1
  have hgh : (actualState (W 6+1) (q 7) j).high = 0 := by
    rw [← hwidth]
    exact htail.1.2.2
  have hcarry : DecimalDigits.carry (q 6) (W 6) = 1 := hg
  obtain ⟨k,b,hjk,hkr,_hkl,_hkh,hneq,hprefix,hbc,_hb1,_hb8,hbal⟩ :=
    actual_first_non_nine_exit_with_balance (q 6) (q 7) (W 6) j 4
      (ha 6 (by decide)) hAg hcg hcarry hroom hgl hgh
      (by decide) (by decide) hbalance
  have htailseq : ∀ n, j+n ≤ k → TailPorts W q (j+n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using htail
    | succ n ih =>
      intro hnk
      have hprev := ih (by omega)
      have ht : ∀ r, r < 3 →
          Transition
            (actualState (W (r+7)) (q (r+7)) (j+n))
            (q (r+7) (j+n))
            (actualState (W (r+7)) (q (r+7)) ((j+n)+1)) := by
        intro r hr
        have hm := hmin (r+7) (by omega) (by omega)
        exact actual_transition_full (W (r+7)) (q (r+7))
          (ha (r+7) (by omega)) (j+n) (by omega)
      have he : ∀ r, r < 3 →
          emit (actualState (W (r+7)) (q (r+7)) (j+n))
            (q (r+7) (j+n))
            (actualState (W (r+7)) (q (r+7)) ((j+n)+1)).high =
              q ((r+1)+7) (j+n) := by
        intro r hr
        have hm := hmin (r+7) (by omega) (by omega)
        have hm' := hmin ((r+7)+1) (by omega) (by omega)
        have hx := (actual_emit_full (W (r+7)) (q (r+7))
          (ha (r+7) (by omega)) (j+n) (by omega)).trans
            (hcols (r+7) (by omega) (j+n) (by omega)).symm
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hx
      have hm10 := hmin 10 (by decide) (by decide)
      have hs := nine_tail_preserves_ports
        (fun r => actualState (W (r+7)) (q (r+7)) (j+n))
        (fun r => actualState (W (r+7)) (q (r+7)) ((j+n)+1))
        (fun r => q (r+7) (j+n)) ht he
        hprev.1 hprev.2.1 hprev.2.2
        (hprefix (j+n) (by omega) (by omega))
        (hbinary (j+n) (by omega))
      have hn : TailPorts W q ((j+n)+1) := hs.2.2.2
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hn
  have htend : TailPorts W q k := by
    have hx := htailseq (k-j) (by omega)
    have hind : j+(k-j) = k := by omega
    simpa only [hind] using hx
  have hb4 : b = 4 := by
    rcases hbc with heq | heq
    · exact heq
    · have hb5 : b = 5 := by omega
      have hfit : ∀ r, 6 ≤ r → r < 11 → k+1 < W r := by
        intro r hr hrl
        have hm := hmin r hr hrl
        omega
      have hwidth' : W 6 ≤ W 7 := by omega
      have hgk : (actualState (W 6) (q 6) k).overflow = 1 := hg
      have hbk : (actualState (W 6) (q 6) k).delay.toNat+
          (actualState (W 6) (q 6) k).low =
            5+(actualState (W 6) (q 6) k).high := by
        simpa only [hb5] using hbal
      have hbn : ∀ c, c < 2 →
          q 10 (k+c) = 0 ∨ q 10 (k+c) = 11 := by
        intro c hc
        exact hbinary (k+c) (by
          have hx := hfit 10 (by decide) (by decide)
          omega)
      have hn := physical_balance_five_forces_nine W q k ha hcols
        hfit hwidth' hkr hgk hbk htend.1 htend.2.1 htend.2.2 hbn
      exact False.elim (hneq hn)
  refine ⟨k,hjk,hkr,hneq,hprefix,htend,?_⟩
  simpa only [hb4] using hbal

#print axioms actual_first_non_nine_exit_balance_four
end Direct196Overflow.AZeroNineRunSuffix
