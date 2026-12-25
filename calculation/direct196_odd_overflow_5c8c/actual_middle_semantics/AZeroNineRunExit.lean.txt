import P196.Direct196Overflow.AZeroNineRoom

/-!
The original finite physical row has a first non9 coefficient after a
low1/high0 port. The exit retains that SAME row's low/high ports and
the exact strict bound2*k<L. Every earlier coefficient from j is9.
No freely chosen path, additional row, or orbit reachability is assumed.
-/
namespace Direct196Overflow.AZeroNineRunExit
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroNineRoom
set_option autoImplicit false
set_option Elab.async false

private def HasFirstExit (q : Nat → Nat) (L j : Nat) : Prop :=
  ∃ k, j ≤ k ∧ 2*k < L ∧
    (actualState L q k).low = 1 ∧
    (actualState L q k).high = 0 ∧ q k ≠ 9 ∧
    ∀ i, j ≤ i → i < k → q i = 9

theorem actual_first_non_nine_exit
    (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (hroom : 2*j < L)
    (hl : (actualState L q j).low = 1)
    (hh : (actualState L q j).high = 0) :
    ∃ k, j ≤ k ∧ 2*k < L ∧
      (actualState L q k).low = 1 ∧
      (actualState L q k).high = 0 ∧ q k ≠ 9 ∧
      ∀ i, j ≤ i → i < k → q i = 9 := by
  have aux : ∀ n, ∀ start, L-start = n →
      2*start < L →
      (actualState L q start).low = 1 →
      (actualState L q start).high = 0 →
      HasFirstExit q L start := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro start hmeasure hroom' hl' hh'
      by_cases hn : q start = 9
      · have hstart : start < L := by omega
        have hnextroom := actual_nine_advances_room
          q L start ha hroom' hl' hh' hn
        obtain ⟨hnextlow,hnexthigh⟩ := nine_next_ports
          q L start ha hstart hl' hh' hn
        have hdecrease : L-(start+1) < n := by omega
        obtain ⟨k,hsk,hkr,hkl,hkh,hneq,hprefix⟩ :=
          ih (L-(start+1)) hdecrease (start+1) rfl
            hnextroom hnextlow hnexthigh
        refine ⟨k,?_,hkr,hkl,hkh,hneq,?_⟩
        · omega
        · intro i hi hik
          by_cases heq : i = start
          · simpa only [heq] using hn
          · exact hprefix i (by omega) hik
      · refine ⟨start,Nat.le_refl start,hroom',hl',hh',hn,?_⟩
        intro i hi hik
        omega
  exact aux (L-j) j rfl hroom hl hh

#print axioms actual_first_non_nine_exit
end Direct196Overflow.AZeroNineRunExit
