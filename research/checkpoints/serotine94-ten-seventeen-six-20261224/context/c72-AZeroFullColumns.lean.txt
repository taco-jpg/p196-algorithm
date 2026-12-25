import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
Full-column compatibility for the ten-row A obstruction. The finite search
may cross the centre of its shortest row. Its original literal states still
satisfy the local transition and emission identities at every i < L.
This does not extend the definition of a complete accepting folded path.
-/
namespace Direct196Overflow.AZeroFullColumns
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem actual_next_full (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i < L) :
    actualState L q (i + 1) =
      nextState (actualState L q i) (q i) (actualState L q (i + 1)).high := by
  have hd := folded_delay_update q L i hi ha.2.2.2.1
  have hs : L - 1 - i = L - (i + 1) := by omega
  rw [hs] at hd
  simp only [actualState,nextState]
  rw [hd]
  simp [carry]

/-- The original local transition remains valid through every physical
column, including columns beyond the folded half. -/
theorem actual_transition_full (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i < L) :
    Transition (actualState L q i) (q i) (actualState L q (i + 1)) := by
  refine ⟨ha.2.2.1 i hi,?_,?_,?_,actual_next_full L q ha i hi⟩
  · intro hfalse
    have hi0 : i = 0 := by
      by_cases hz : i = 0
      · exact hz
      · have hp : 0 < i := by omega
        simp [actualState,hp] at hfalse
    simpa [hi0] using ha.2.1
  · exact carry_bounded q L ha.2.2.1 (L-(i+1)) (by omega)
  · have hh := (folded_carry_transition q L i hi ha.2.2.2.1).2
    have hs : L-1-i = L-(i+1) := by omega
    simpa only [actualState,hs] using hh.symm

/-- Reuse the accepted full-width emission identities in both carry cases. -/
theorem actual_emit_full (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (i : Nat) (hi : i < L) :
    emit (actualState L q i) (q i) (actualState L q (i+1)).high =
      nextColumns q L i := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hc : carry q L = 0
  · exact actual_emit_no_overflow L q i hi ha.2.2.2.1 hc
  · exact actual_emit_overflow L q i hi (by omega)

#print axioms actual_transition_full
#print axioms actual_emit_full
end Direct196Overflow.AZeroFullColumns
