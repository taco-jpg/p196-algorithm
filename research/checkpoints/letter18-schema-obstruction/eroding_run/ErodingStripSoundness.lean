import ErodingStripAccounting

/-! Soundness of the shifted-strip path interface against the unchanged
original Horn relation. The residual repeated-block length is preserved
through all edges; the explicit endpoint offsets may change. -/

namespace Fusion196.Loops.ErodingAccounting

open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option autoImplicit false
set_option Elab.async false

theorem shift_word (a : Strip) (r n : Nat) :
    (shift a r).word n = a.word (r + n) := by
  unfold shift Strip.word
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.replicate r a.letter)
    (List.replicate n a.letter) a.post, List.replicate_append_replicate]

theorem shifted_edge_accepted {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (h : Horn M R)
    (a b : Strip) (r s : Nat) (v : Witness)
    (he : legal (shift a r) (shift b s) v = true) (n : Nat)
    (ha : M.accepts (a.word (r + n))) :
    M.accepts (b.word (s + n)) := by
  rw [← shift_word a r n] at ha
  rw [← shift_word b s n]
  exact legal_ok h (shift a r) (shift b s) v he n ha

theorem shifted_path_accepted {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (h : Horn M R)
    {a b : Strip} {r s total : Nat} (hp : ShiftedPath a r b s total)
    (n : Nat) (ha : M.accepts (a.word (r + n))) :
    M.accepts (b.word (s + n)) := by
  induction hp with
  | refl => exact ha
  | cons v he tail ih =>
      exact ih (shifted_edge_accepted M R h _ _ _ _ v he n ha)

#print axioms shift_word
#print axioms shifted_edge_accepted
#print axioms shifted_path_accepted

end Fusion196.Loops.ErodingAccounting
