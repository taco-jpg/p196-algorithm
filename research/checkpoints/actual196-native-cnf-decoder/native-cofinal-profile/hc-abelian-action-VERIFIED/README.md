# Finite abelian transition group action: exact local cover at two different physical HC cells; global criterion

## What is proved

The original DFA's alphabet is 0 through 18. For an auxiliary finite DFA G, the exact predicate `AbelianLetterAction G` means that its original-letter transitions are injective finite permutations and commute pairwise. No conditions are imposed on the totalization outside the physical alphabet.

* `abelian_action_exponent`: one positive common exponent p exists for every letter and every finite state. This is obtained from finite unary orbit periodicity, injective cancellation and a finite common multiple, without assuming a supplied exponent.
* `abelian_parikh_action_eq`: full source letter counts modulo p determine the **entire** transition action, for every start state, via canonical count blocks and commuting adjacent swaps.
* `parikh_C_abelian_action_matching` and `parikh_C_abelian_parity_matching`: reproduce every alphabet-valid source word's entire group action at the existing first physical descending cell (HC packed 28448, slot4 → C packed5993,slot7) beyond any cutoff. Use 2p to preserve physical parity, including odd p.
* `parikh_C_abelian_local_cover`: any genuinely cofinally physical source group-state/parity fiber at that cell has a cofinal original descending C exit.

## Distinct unary cell: absence of a full-letter basis does NOT mean failure of group coverage

At mixed node (1,35098,5891), the scalar exploratory SCC had one vertex and one source9/output18 self-loop (diagnostic only). The **checked exact** head predecessor gate over all 29 head states and 19 letters proves that head-state10 is reached only on letter9 from original start0 or itself, and there is no return to start. Thus all alphabet-valid words in the whole HC source cell (8,10,8), packed35098, are literally 9^n; not merely the particular SCC repeat segment.

Exact original reach [9,9]→[18,18], q9→18 loop, and original terminal slot0→0 with no terminal extra give original Link 9^(n+2)→18^(n+2) for every n. Both source parities have strictly lower C rank at fixed target packed5891. `unary_C_abelian_local_cover` reproduces **all physically realizable group-state/parity fibers** there using length congruence modulo 2p. A 19-direction basis is impossible for this cell, but not needed.

## Exact missing GLOBAL hypothesis

`HCActionCover G` requires every cofinally physically realizable HC source cell, physical parity and group start-state fiber to have either a denied compact cell, or an original cofinal mixed H/C descending exit using the SAME source group-state and parity. The target full HC state and group state need not be fixed in the witness-selection stage: finite cofinal pigeonhole extracts them, and original terminal-center width delta determines the target parity. The predicate is **not proved globally**. Only two disjoint source cells have the exact local property here.

`no_original_hc_action_profile G M B hcover hobs`: conditional on that cover and eventual acceptance factorization through HC+parity+the auxiliary finite memory state, original Closed and Safe rule out the original seed. This precise conditional result works even for arbitrary finite G given the cover. No assertion that all finite abelian group memory is excluded, no unrestricted no-finite-DFA theorem and no claim that either virtual witness occurs along the actual 196 trajectory.

## Verification

Five modules, 36 checked theorems plus seven critical definitions. Strict source build with Lean 4.19.0, official kernel replay of exact unchanged retained objects and fresh imported signatures/axioms all exit0. Only propext, Classical.choice and Quot.sound. All source/object hashes and byte counts in the receipt. No native_decide, sorry or admit. Detached immutable checkpoint; no ref mutation.
