import P196.Direct196Overflow.AZeroFullColumns

/-!
A physical low1/high0 input9 step stays strictly before its row centre.
The odd central coefficient cannot be9. At the next even centre, the
same original transition would retain unequal low/high carry ports.
The width-one-less corollary is arithmetic only: an actual preceding
growing row may supply its width equality separately.
-/
namespace Direct196Overflow.AZeroNineRoom
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
set_option autoImplicit false
set_option Elab.async false

/-- Both successor ports come from the same original actual transition. -/
theorem nine_next_ports
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (hj : j < L)
    (hl : (actualState L q j).low = 1)
    (hh : (actualState L q j).high = 0)
    (hn : q j = 9) :
    (actualState L q (j+1)).low = 1 ∧
      (actualState L q (j+1)).high = 0 := by
  have ht := actual_transition_full L q ha j hj
  have hl' : (actualState L q (j+1)).low = 1 := by
    have hx := congrArg State.low ht.2.2.2.2
    simpa only [nextState,hl,hn,Nat.reduceAdd,Nat.reduceDiv] using hx
  have hb := ht.2.2.1
  have hquot := ht.2.2.2.1.trans hh
  have hh' : (actualState L q (j+1)).high = 0 := by omega
  exact ⟨hl',hh'⟩

/-- A single input9 advances the strict physical centre bound by one
column; it is not a claim about an arbitrary freely chosen path. -/
theorem actual_nine_advances_room
    (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (hroom : 2*j < L)
    (hl : (actualState L q j).low = 1)
    (hh : (actualState L q j).high = 0)
    (hn : q j = 9) : 2*(j+1) < L := by
  have hj : j < L := by omega
  obtain ⟨hl',hh'⟩ := nine_next_ports q L j ha hj hl hh hn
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

/-- If this row has width one more than W, the same input9 preserves
the non-strict centre room for W at the following column. -/
theorem width_one_less_nine_advances_room
    (q : Nat → Nat) (L W j : Nat)
    (ha : Admissible L q) (hwidth : L = W+1)
    (hroom : 2*j ≤ W)
    (hl : (actualState L q j).low = 1)
    (hh : (actualState L q j).high = 0)
    (hn : q j = 9) : 2*(j+1) ≤ W := by
  have hstrict : 2*j < L := by omega
  have hnext := actual_nine_advances_room q L j ha hstrict hl hh hn
  omega

#print axioms nine_next_ports
#print axioms actual_nine_advances_room
#print axioms width_one_less_nine_advances_room
end Direct196Overflow.AZeroNineRoom
