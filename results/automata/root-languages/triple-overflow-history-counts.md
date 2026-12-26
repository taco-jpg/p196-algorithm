# Triple-ones canonical-root classification and exact count
**LEAN-VERIFIED.** Converts the paper theorem in [Agent12TripleOnesRoot.md](../../../reports/obstructions/overflow-schedules/repeated-triple-overflow-root-obstruction.md).
For every `r>=1`, `k>=1`, the decimal canonical root with time-rooted schedule `(111 0^r)^k` has a temporally closed first-column history exactly when `r=4`.
The proof uses the existing exact `MultiCounterJunction.TStep` and `PaperRootRun.CanonicalRootColumn` semantics in both directions.
The first triple forces coefficients `18,9,10,1`; a fifth zero cannot occur in any continuation.
Exactly four single-block returns remain: carries `(a,1,b,0,0,1,0)`, with independent bits `a,b`, and coefficient itinerary `18,9,10,1,2,4,9,18`.
For arbitrary `k`, the proof gives a bijective encoding by `2k` free bits and a complete duplicate-free enumeration of length `4^k`.
Histories retain their initial coefficient and every actual guessed high carry; coefficients are uniquely determined, and no rotational quotient is taken.
`exact_history_count` also proves zero histories for every other `r`; `canonical_column_exists_iff` gives the same existence classification in the original column relation.
No complete exterior, higher-column SCC, center, ordinary-orbit realization, Lychrel certificate, or finite control census is claimed.
Lean: `lean/P196/Automata/RootLanguages/TripleOnes/`; registry: `lean/registry.d/automata/root-languages/triple-ones/TripleOnes.json`.
