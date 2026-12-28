# Independent UpperTen component review

The new generic theorem has 21 arguments. The actual-history wrapper has exactly the prior 51 arguments and retains the entire WrapFilter conclusion as its first conjunct, including the expanded literal row predicates. Its only new actual-history condition is the conclusion implication `P 30 = 10 → ...`.

## Generic transition

The incoming reflected carry of A is one. The reflected recurrence and the next carry bound therefore give `9 ≤ A (i+1) ≤ 18`. The growing A-to-P emission uses `A i = 9`, low A at `i+1` equal to zero, and the reflected carry equal to one. Its second decimal remainder vanishes, giving `P (i+1) = A (i+1) % 10`.

The actual value `P i = 10` gives low P at `i+1` equal to one. The growing P-to-U emission consequently becomes `(P (i+1)+1)%10 + backP(i+1)`.

For `A (i+1)=9`, the proof obtains `P (i+1)=9`, `U (i+1)=backP(i+1)≤1`, low A after the column equal to zero, and reflected A after the column equal to one. The stronger width is justified: if `V<i+4`, that reflected index is zero or one. Both initial carries are zero because `A 0≤9`, contradicting the reflected carry of one. Thus `i+4≤V` and `i+6≤L`; at column 30 these are `V≥34` and `L≥36`.

For `A (i+1)≥10`, the admissible upper bound gives `P (i+1)≤8`. Hence reflected P is zero and the next U remainder does not wrap. The exact relations are `P (i+1)+10=A (i+1)` and `U (i+1)+9=A (i+1)`. The same A witness is matched at base `A (i+1)-9`, with low P after the column zero. The existing checked `matched_terminal_room` API applies with the original A head and terminal growth; it yields `i+2<V` and `i+4<L`.

The two alternatives are exhaustive and necessary. They do not establish realization of either alternative or an unconditional continuation.

## Actual-history application

The wrapper calls the entire prior theorem on the same A, P, U, V, W and L. Under `P30=10`, the prior normal alternative `P30≤7` is impossible. The retained upper alternative supplies `A30=9`, low A31 zero and reflected A31 one, while the prior conditional width supplies enough interior room. The generic theorem is then instantiated at index 30; only natural-number index addition is normalized. No replacement existential witness or new caller premise is introduced.

## Saved execution and historical failure

The saved current compile, official replay and imported literal audit all returned zero on the same 1,242,056-byte object. All thirty dependency-object identities and the pinned Foundation/runtime identities match. The current source and literal audit emit only the standard `propext`, `Classical.choice` and `Quot.sound` axioms. The initial failed compile is retained separately; its `sorryAx` diagnostic is rejected evidence. The sole correction makes the `carry A 1` recurrence and `A0+0` simplification explicit, without changing either public header or any audit byte.

This review performs DATA and source inspection only. It reruns no Lean stage, historical checker or finite enumeration. The historical WrapFilter wrapper timing qualification remains attached to that supplier and is not a claim about child-only measured wall time. Current global admission, full original196 compilation and branch closure remain unclaimed.
