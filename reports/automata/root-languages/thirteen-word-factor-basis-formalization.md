# Complete thirteen-word open-root factor basis

**LEAN-VERIFIED.** This package converts the complete mathematical PAPERPROOF in `results/automata/root-languages/complete-decimal-forbidden-factor-basis.md`. Its source calculation is `calculation/periodic/decimal-exteriors/census/py/factor_basis.py`, available in the repository's git tree. The proof covers arbitrary finite word lengths. The separate weighted Aho construction and numerical necklace census are outside this package.

## Exact transition and language

For a binary overflow symbol g and coefficients x,y in 0 through 18, `Edge g x y` uses the existing actual `P196.PaperRootRun.RootStep 10 g x y`, with both coefficient bounds retained. That relation is defined from `MultiCounterJunction.TStep` at the literal canonical root port. Its proved arithmetic description is

\[
\exists h\in\{0,1\},\qquad
\left\lfloor\frac{x+h}{10}\right\rfloor=g,
\qquad y=(x\bmod10)+
\begin{cases}
1,&g=1,\\
(x+h)\bmod10,&g=0.
\end{cases}
\]

`Reach w x y` is the finite path relation obtained by composing these actual transitions. `Live w` means that some initial coefficient x and some final coefficient y in 0 through 18 admit such a path. The endpoints need not coincide.

The existing F1 construction uses positive coefficients and a closed-path language. `positive_edge_iff` and `positive_reach_iff` prove the exact reusable correspondence when the initial coefficient is positive; positivity propagates along actual transitions. `zero_edge_iff` separately proves that zero has precisely the two outgoing edges 0→0 and 0→1, both labeled zero. `edge_into_zero` proves that only the zero self-edge enters zero. Thus zero is explicitly retained throughout the new subset construction.

`open_and_closed_differ` gives concrete checked distinctions: the one-symbol word 1 is live as an open path but fails the positive F1 closed language, while the zero coefficient gives a closed path for the one-symbol word 0 that is absent from that positive closed language. The published F1 semantics therefore cannot silently replace the source's open 19-state model.

## Exact subset image

`table` contains all outgoing coefficient masks for both symbols. `table_correct` checks each of its 2×19×19 entries against the actual `Edge` relation using Lean's kernel. The generic F1 bit-image lemma is reused only as a theorem about finite bitsets.

`after g m` computes the union of actual outgoing images from a mask m. `after_bits` proves that a target bit is set exactly when a source bit and an actual edge witness exist. `runMask` iterates these images along a word; `live_iff_state` proves

\[
\operatorname{Live}(w)
\iff\operatorname{runMask}(2^{19}-1,w)\ne0.
\]

The image bounds are proved for every input mask. The zero mask is absorbing. The two initial images are exactly 524287 and 2046. In particular, a leading zero symbol leaves the full starting subset unchanged, as formalized by `live_zero_prefix`.

## Complete subset-pair graph

For a nonempty live word w, retain the ordered pair

\[
\bigl(\operatorname{wordState}(w),
      \operatorname{wordState}(w.\operatorname{tail})\bigr).
\]

The first component records paths reading the full word; the second records paths reading the word after deleting its first symbol. Appending a symbol applies the same actual image operation to both components.

`GraphData` contains 42 explicit distinct pairs. `transition_certificate` proves every listed edge against `after`; the distinguished index 42 denotes a transition whose full-word component becomes zero. `witness_certificate` supplies an actual nonempty live word reaching every listed pair. `reachable_pair` proves closure of the list under every additional live continuation. Combining these directions, `exact_reachable_pairs` proves that the listed pairs are exactly all reachable pairs, not merely a set containing the sampled pairs. `graph_cardinalities` checks the count 42 and pairwise distinctness.

A killing edge has zero full-word image and nonzero suffix image. There are exactly eight:

\[
(8,1),(9,1),(14,1),(17,0),(25,0),(26,0),(35,0),(40,0).
\]

The parent state has nonzero full-word component, so these are exactly the edges on which a live prefix first dies while its one-symbol-deleted suffix remains live. `kill_path_iff` relates the inductive graph path to the literal mask conditions: final full word dead, final suffix live, and final proper prefix live.

## Acyclic core and unbounded completeness

Each graph node carries an explicit natural rank. `rank_certificate` proves the following facts against all 84 actual transitions:

- Every killing edge starts at a positive-rank node.
- Any edge entering a positive-rank node strictly decreases rank.
- Every rank is at most 11.

`KillPath.rank_bound` therefore bounds the length of any path ending at a killing edge by its initial rank. `CoreWalk.decreasing` proves the corresponding sum inequality for every path wholly inside the positive-rank core. `surviving_core_acyclic` excludes every nonempty closed path in that induced graph.

The recursive function `killWords n i` enumerates killing continuations using at most n further symbols. Its soundness and completeness are proved by induction. The bound n=11 is then derived from the rank theorem for every possible killing continuation. No hypothesis restricts the input word's length. `surviving_core_exact` proves that positive rank is equivalent to the existence of a killing continuation. The explicit core has exactly 21 nodes.

Starting from both one-symbol initial states, `exact_enumeration` proves that this complete enumeration is a permutation of precisely the following 13 words:

```text
1101
1111
11001
100000
10000100
10000110
11000111
1000010100
1000010110
1100010111
11000101010
100001010110
110001010111
```

The finite equality is checked by the Lean kernel. Its all-length interpretation comes from the graph-rank completeness theorem above.

## Minimality and the complete factor theorem

`MinimalDead w` means that w is dead and every strictly shorter contiguous factor is live. `MinimalEnds w` uses the source's two endpoint tests: w is dead, its final-symbol-deleted prefix is live, and its first-symbol-deleted suffix is live.

Every proper contiguous factor lies inside one of these two words. Since the open-path language is closed under taking factors, `minimal_ends_iff` proves equivalence of the definitions. `basis_minimal_ends` checks the two live endpoint masks and dead whole-word mask for each listed word. This proves the full proper-factor minimality of every basis element, including the empty factor.

Conversely, a minimal dead word determines a killing path from one of the two initial states. The unbounded graph theorem places it in the complete enumeration. The resulting theorem is

\[
\operatorname{MinimalDead}(w)\iff w\in\operatorname{basis}.
\]

Strong induction on an arbitrary dead word's length then either finds a dead shorter prefix or suffix, or recognizes the word itself as minimal. This proves

\[
\neg\operatorname{Live}(w)
\iff\exists v\in\operatorname{basis},\quad v\text{ is a contiguous factor of }w.
\]

`live_iff_avoids_basis` exposes the equivalent avoidance criterion. `basis_antichain` proves that no listed word is a proper factor of another. `maximal_minimal_length` proves that the greatest minimal dead-word length is exactly 12, including an explicit length-12 witness. `complete_factor_basis` collects the exact cardinality, distinctness, minimality and all-length factor classification.

## Actual cyclic consequence

`cyclic_factor_live` starts from the existing `CanonicalRootColumn 10 p g x`, including its actual root transitions, positive period, coefficient bounds and time closure. Its periodic-step theorem constructs an actual open coefficient path through every cyclic factor, even when that factor crosses the period boundary multiple times.

Consequently, `all_basis_cyclic_forbidden` excludes all 13 listed factors at every cyclic position of every such actual root column. This is a necessary obstruction. The theorem does not assert that every word avoiding these factors admits a closed root trajectory, or that a root trajectory extends to an entire spatial B-cycle.

## Verification and exact scope

The package contains eight modules and 37 registered endpoints. All modules compile with Lean4.19.0 and Std. The separate local kernel replay passed in 6.188 seconds with peak resident memory 505852 KB. The endpoint axiom audit passed in 1.131 seconds with peak resident memory 417396 KB; every printed dependency is among `propext`, `Classical.choice` and `Quot.sound`. Source token and whitespace checks passed. An independent semantic review checked all eight modules against the original note and Python source, including the open/closed distinction, exact reachable graph, all-length completeness and actual cyclic bridge. The repository's official verifier remains the publication gate.

This closes the complete mathematical factor-basis proof in `Agent12RootFactorBasis`, including its 42/21/8 graph certificate and all-word minimality. The source's 27-state weighted Aho automaton, Burnside/Mobius necklace counts, finite regression totals and numerical exclusions remain separate computational statements. No claim about those counts is attached to this package.
