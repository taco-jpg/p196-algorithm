import P196.Direct196Overflow.AZeroFullColumns

/-!
A SAME actual row with low0/high1 ports has a first non9 coefficient
strictly before its centre. Original input9 transitions preserve those
ports, and central evenness or the even carry meeting prevents an
unbounded run. This is the complementary port case to the existing
low1/high0 interface; no existing source or finite search is changed.
-/
namespace Direct196Overflow.AZeroZeroOneNineExit
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
set_option autoImplicit false
set_option Elab.async false

/-- The same original actual input9 transition preserves low0/high1. -/
theorem nine_next_ports_zero_one
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (hj : j < L)
    (hl : (actualState L q j).low = 0)
    (hh : (actualState L q j).high = 1)
    (hn : q j = 9) :
    (actualState L q (j+1)).low = 0 ∧
      (actualState L q (j+1)).high = 1 := by
  have ht := actual_transition_full L q ha j hj
  have hl' : (actualState L q (j+1)).low = 0 := by
    have hx := congrArg State.low ht.2.2.2.2
    simpa only [nextState,hl,hn,Nat.add_zero,Nat.reduceDiv] using hx
  have hb := ht.2.2.1
  have hquot := ht.2.2.2.1.trans hh
  have hh' : (actualState L q (j+1)).high = 1 := by omega
  exact ⟨hl',hh'⟩

/-- An actual input9 with unequal ports stays strictly before the centre. -/
theorem actual_nine_zero_one_advances_room
    (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (hroom : 2*j < L)
    (hl : (actualState L q j).low = 0)
    (hh : (actualState L q j).high = 1)
    (hn : q j = 9) : 2*(j+1) < L := by
  have hj : j < L := by omega
  obtain ⟨hl',hh'⟩ := nine_next_ports_zero_one q L j ha hj hl hh hn
  by_cases hnext : 2*(j+1) < L
  · exact hnext
  · have widths : L = 2*j+1 ∨ L = 2*j+2 := by omega
    rcases widths with hodd | heven
    · have hparity := ha.2.2.2.2 j hj (by omega)
      omega
    · have hmeet : (actualState L q (j+1)).low =
          (actualState L q (j+1)).high := by
        change DecimalDigits.carry q (j+1) = DecimalDigits.carry q (L-(j+1))
        congr 1
        omega
      omega

/-- A finite SAME-row exit, with the complete original all9 prefix retained. -/
theorem actual_first_non_nine_zero_one_exit
    (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (hroom : 2*j < L)
    (hl : (actualState L q j).low = 0)
    (hh : (actualState L q j).high = 1) :
    ∃ k, j ≤ k ∧ 2*k < L ∧
      (actualState L q k).low = 0 ∧
      (actualState L q k).high = 1 ∧
      q k ≠ 9 ∧ ∀ i, j ≤ i → i < k → q i = 9 := by
  have aux : ∀ n, ∀ start, L-start = n → 2*start < L →
      (actualState L q start).low = 0 →
      (actualState L q start).high = 1 →
      ∃ k, start ≤ k ∧ 2*k < L ∧
        (actualState L q k).low = 0 ∧
        (actualState L q k).high = 1 ∧
        q k ≠ 9 ∧ ∀ i, start ≤ i → i < k → q i = 9 := by
    intro n
    induction n with
    | zero =>
        intro start hdist hstart _hl _hh
        have impossible : False := by omega
        exact impossible.elim
    | succ n ih =>
        intro start hdist hstart hlow hhigh
        have fit : start < L := by omega
        by_cases hn : q start = 9
        · obtain ⟨nl,nh⟩ := nine_next_ports_zero_one q L start ha fit hlow hhigh hn
          have next_room := actual_nine_zero_one_advances_room
            q L start ha hstart hlow hhigh hn
          have dist : L-(start+1) = n := by omega
          obtain ⟨k,hk,kr,kl,kh,kn,hprefix⟩ :=
            ih (start+1) dist next_room nl nh
          refine ⟨k,by omega,kr,kl,kh,kn,?_⟩
          intro i lower upper
          by_cases same : i = start
          · simpa only [same] using hn
          · exact hprefix i (by omega) upper
        · refine ⟨start,Nat.le_refl _,hstart,hlow,hhigh,hn,?_⟩
          intro i lower upper
          have impossible : False := by omega
          exact impossible.elim
  exact aux (L-j) j rfl hroom hl hh

#print axioms nine_next_ports_zero_one
#print axioms actual_nine_zero_one_advances_room
#print axioms actual_first_non_nine_zero_one_exit
end Direct196Overflow.AZeroZeroOneNineExit
