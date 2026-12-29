# REPORT_201 finite control graph: complete Lean coverage

Source: [REPORT_201.md](certificates/bounded-templates/decidability-paper.md), Theorem 201.2 in section 3 and the original-checker threshold equivalence stated in sections 3–4. Cyclic threshold synthesis is imported from the already verified `CertificateBounds208.BoundSynthesis` and `PaperCyclicMinima.Certificate`. The new result completes the finite graph and its exact checker correspondence; it does not claim the bounded-walk theorem or decision cutoff in Theorems 201.4–201.5.

## Exact vertices and their count

`States.lean` uses the unchanged `Agent109.Cert.State`, `Phase` and `Bounded` definitions. `Capped b s` means that each of B, A and C has length at most b. `Vertex b s` adds the original phase and coefficient bounds. The cap is a supplied arbitrary natural number, including 0; it is not a theorem about a universal adequate cap.

The phase list is exactly the original 16 phases 1 through 17 excluding 9. The shared `PaperInterfaceDictionary.boundedWords` enumerates every 19-symbol word of length at most b exactly once. A Cartesian product of one phase and three such words is decoded bijectively to original states. The resulting `states b` is duplicate-free and has exact membership iff `Vertex b s`.

Its exact size is `N_b=16*S_b^3`, where the existing `coreCount b` is the literal sum of `19^a` for `0<=a<=b`. `coreCount_geometric` proves `18*S_b+1=19^(b+1)`, and `coreCount_quotient` gives the source's exact integer quotient formula. Neither symmetry of C nor ordinary numeric realizability restricts the syntactic vertex list, matching the original checker.

## Literal edges and derived finite trim domain

`Links.lean` defines `RawLink s t z` by exactly the four source equations: successor phase `2*tOf(s.c)`, exterior suffix deletion, interface prefix/suffix deletion, and equal center-layer deletion. All four trim counts are retained independently. `Edge b s t z` requires both exact vertices, those raw equations, and the unchanged negated `Agent109.Cert.StepPal` predicate. The terminal carry is always the actual original `gam s`; it is not freely supplied.

`raw_lengths` applies the existing `Br_length`, `Ar_length` and `Cr_length` theorems to the literal equalities. From the source block caps it derives

- `j<=b+1`;
- `j1+j2+gamma<=b+2`;
- `2*k+gamma<=b+2`.

These are the source bounds without truncated natural subtraction. Thus every relevant trim is at most `b+2`; no trim cutoff is added as an assumption. `raw_target_unique` proves that the source and four trims determine at most one target by cancellation of the actual prefixes and suffixes.

`Edges.lean` computes that unique possible target by literal list drop/take operations. `target_of_raw` proves that deletion recovers every target satisfying the original equations. It enumerates all trim tuples in `[0,b+2]^4` and all vertices, then tests the full original equations, target validity and safety. Accepted candidates are stored as `Arc` values containing source, target and all four trims. Distinct trims remain distinct graph edges even when endpoints coincide.

`mem_edges` proves both directions between membership in the executable edge list and the complete literal `Edge` relation. `edges_nodup` proves no multiplicities are accidentally duplicated. The candidate count is exactly `N_b*(b+3)^4`, and filtering gives the source bound `E_b` on the actual edges. Every listed edge has both endpoints in the listed state set. An enumeration over arbitrary source/target pairs is not substituted for the sharper unique-target count.

## Signed weights, actual transitions and safety

The weights `gainG` and `gainH` are exactly `gamma+j+j1-2` and `gamma+j2+k-2` in Int. They coincide definitionally with the original accounting gains after erasing thresholds. `gain_bounds` proves the source's sharper bounds `-2<=gainG<=2*b+1` and `-2<=gainH<=b+(b+2)/2`. `gain_absolute_bounds` proves both absolute values are at most `D_b=2*b+2`, including b=0.

`Semantics.lean` reuses the already verified independent-phase and arbitrary-band normalization theory, specializing its phases to `c` and `18-c`. It proves that the specialized word, terminal carry and finite palindrome test equal the original definitions. `normalized_palindrome_iff` then proves, for every legal syntactic vertex and every G,H>=2, that the full actual normalized word is a palindrome exactly when the original StepPal holds. This proof requires neither an ordinary integer realization nor symmetry of the supplied center.

`edge_word_step` gives the complete actual `stepWord` identity at every listed edge, with output lengths `g+gamma+j+j1` and `h+gamma+j2+k` for input lengths `g+2,h+2`. `edge_signed_update` proves these natural lengths have exactly the signed changes used as graph weights. The identity itself remains valid even if an output length is below 2; the original family-domain requirement is enforced by the threshold floors and inequalities below. `edge_ordinary_step` and `edge_ordinary_nonpalindrome` transport the literal statements to the accepted `Lychrel196.step` whenever an ordinary integer realizes the source word.

## Exact original LocalOK correspondence

`localOK_iff_edge_thresholds` proves that, between vertices of the capped graph, the unchanged `LocalOK s t L L'` is equivalent to the literal graph edge using all four trims of L together with

- both source lower thresholds at least 2;
- the next outer lower threshold at most the source threshold plus `gainG`;
- the next inner lower threshold at most the source threshold plus `gainH`.

The arithmetic is over signed integers and is proved equivalent to the original natural-number inequalities with the added 2. No guard, phase equation or raw block equality is omitted. Along a cycle, each state's floor is present, so each target band remains in the same original domain. `edge_iff_structural` also connects graph edges to the original structural relation; its safety implication uses the existing complete complementary-phase nonpalindrome theorem rather than an extra premise.

## Nonempty closed walks and unchanged acceptance

`Cycles.lean` defines a walk by its finite observed period and indexed original states and trims. `ClosedWalk b W` requires a positive period and membership of every actual arc from state i to state (i+1 mod P) in the finite edge list. It permits repeated vertices and combinations of cycles. No simple-cycle, SCC, positive-individual-edge or finite period cap condition is substituted for a general closed walk.

Every certificate accepted by the original Boolean `check` and satisfying the supplied block cap yields such a closed walk. Its states and trims are the exact original `st` and `lk` data, and both total gains coincide with the original finite accounting sums. The existing checker accounting derives nonnegative totals; these are not an extra hypothesis in `checked_nonnegative_walk`.

Conversely, `walkCertificate` records every state and trim of an actual closed walk. Membership in the edge list supplies the full original structural relation. `walk_thresholds_iff` applies the existing exact cyclic bound synthesis to prove that original thresholds exist iff both graph totals are nonnegative. `synthesizedCertificate` uses the verified least natural cyclic bounds and the unchanged `withBounds` construction. `synthesized_accepted_iff` proves exact Boolean acceptance; every state, trim, displayed period and total gain is preserved.

`graph_walk_reconstruct` gives the complete accepted-certificate witness with those preservation properties. `checked_bounded_iff_closed_walk` states the equivalence separately for every supplied period P, including the correct impossible P=0 case. `bounded_acceptance_iff_nonnegative_walk` removes the displayed period parameter while retaining nonempty walks. `finite_control_graph` assembles the exact finite state/edge counts, complete memberships, uniform weight bound and same-period acceptance equivalence.

## Scope and verification

The result covers the complete original complementary-band checker graph for every specified finite block cap. It does not give a uniform adequate block cap, construct an accepting cycle, or assert a decimal Lychrel integer. The conversion to a nonnegative closed-walk problem does not by itself bound the length of a required walk. Theorems 201.4–201.5, their explicit cutoff and terminating finite search, and the general uniform-translation framework of 201.6 remain separate claims.

All six modules compile with Lean 4.19.0 and Std. Main prints all 40 registered endpoints for axiom inspection, and each new module is independently replayed with `lean4checker`. No admitted proof, native proof evaluation, additional axiom, assumed trim bound, assumed recurrence or finite orbit sample is used. The only permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`.
