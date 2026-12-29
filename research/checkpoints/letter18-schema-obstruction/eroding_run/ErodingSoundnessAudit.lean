import ErodingStripSoundness

open Fusion196.Loops Fusion196.Loops.ErodingAccounting
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option autoImplicit false
set_option Elab.async false

example (a : Strip) (r n : Nat) :
    (shift a r).word n = a.word (r + n) := shift_word a r n

example {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (h : Horn M R)
    (a b : Strip) (r s : Nat) (v : Witness)
    (he : legal (shift a r) (shift b s) v = true) (n : Nat)
    (ha : M.accepts (a.word (r + n))) :
    M.accepts (b.word (s + n)) :=
  shifted_edge_accepted M R h a b r s v he n ha

example {N : Nat} (M : DFA N)
    (R : State → Fin N → Fin N → Prop) (h : Horn M R)
    {a b : Strip} {r s total : Nat} (hp : ShiftedPath a r b s total)
    (n : Nat) (ha : M.accepts (a.word (r + n))) :
    M.accepts (b.word (s + n)) :=
  shifted_path_accepted M R h hp n ha

#print axioms shift_word
#print axioms shifted_edge_accepted
#print axioms shifted_path_accepted
