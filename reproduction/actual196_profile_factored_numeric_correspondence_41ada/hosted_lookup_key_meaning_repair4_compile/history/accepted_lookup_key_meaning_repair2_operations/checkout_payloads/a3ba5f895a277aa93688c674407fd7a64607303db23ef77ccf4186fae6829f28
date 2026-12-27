# Compact native separator mapping

Status: source-only mapping proposal. The two Compact endpoint acceptances, a concrete reference-pivot certificate and numeric source/control review remain unresolved.

## Exact proposed clause

For a fixed reference transition table delta on N states and 19 valid letters, and canonical pivot (i,a,b), use

`-ID('Rc',a,b,native_tuple(i)) OR OR_(q<N,s<19) -ID('d',q,s,delta[q][s])`.

This has one existing negative Rc literal and 19N existing negative transition literals. At N36 the total is 685 literals. The typed Rc and d key domains are distinct. With the checked injective existing-ID map, the 19N transition keys are distinct because their (q,s) coordinates differ. No new variable or collector alias is required. All rows are included; no unreachable DFA row is fixed and no cutoff K is chosen.

## Reused semantic bridge

The accepted BooleanDFA.transition_iff states, under OneHot, that B.d q s p = true iff B.toDFA.step q s.val = p. Substituting the reference successor for p and negating both sides gives exactly each negative reference-transition literal. Fin N and Fin 19 enumerate the same finite q,s domains as the clause. The Rc literal denotes the same canonical pivot relation. Thus the interpretation of this particular numeric clause matches Compact.Clause once the original typed-ID interpretation has been checked.

Compact.valid_for_native_DFA requires a canonical pivot, actual reference unreachability, and CutSupport for the chosen candidate witness. Compact.falsified_by_reference says that the same reference transition table with its selected pivot true falsifies the clause. Neither theorem proves that an arbitrary forward-closed Rc assignment already has CutSupport. The intended preservation argument chooses the existing canonical least-Reach witness and retains the existing same-DFA finish/safety/collector composition; no full-CNF equivalence is asserted by this proposal.

## Concrete evidence still required

A reference table and a genuinely verified unreachable pivot are absent. One possible later finite certificate is a canonical-cell set containing the INIT seed, closed under every actual native row and both reference DFA transitions, and excluding the pivot. The existing Reach induction explains the obligation, but no certificate producer/checker or new proof of it is supplied here. A plain caller boolean must never authorize emission.

The exact native Python learner source was not restored in this inspection. Its expected original SHA is 63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df. The accepted Boolean-DFA transition theorem is available and pinned; final runtime one-hot clause and model extraction correspondence must be bound to the original learner before an emitter is activated.

## Existing constructor boundary

The inspected current driver requires iteration == 0 and raises if full closure would refine or restart. A candidate-derived clause therefore cannot be followed by an implicit extra solve in that driver. A later source change needs its own bounded construction contract. The active sibling 2/5 proof batch remains unchanged.

## Bounded duplicate check

A read-only search of the cached strengthened native source, excluding proof payloads, found no compact-reference separator emitter. The CompactClauses matches implement storage and journaling. This is a cached-tree finding, not a claim about all repository history or current coordination comments.
