# Exact arbitrary-motif pumping scout

**Status: no decimal Lychrel seed, no accepted all-time macro.** Source-only checkpoint, outside the verified build.

The original full folded transducer state is (overflow, low carry, reverse high carry, delayed high digit, started). For a valid base row A B C with nonempty A,B, equal full states at the two cuts surrounding B allow arbitrary repetition of the exact B path. The output is A' (B')^k C', with the same true center/terminal extra pair as the original output. This follows by concatenation of genuine Transition paths, retaining initial and Terminal states, and the existing exact accepting-state/output theorems.

Cut transport is exact: if inserting a motif B at one cut or C at a later cut gives identical expanded words, cancellation gives B X = X C for the intervening word X. Inductively B^k X = X C^k for every k. This enables dynamic relocation of the pumped motif, including nonhomogeneous motifs.

Safety is checked at every clock on the original two bad patterns: all raw coefficients <=9, or outer coefficient 11 and all raw coefficients in {0,11}. Inserting motifs retains the base high/nonexception witnesses, outer coefficient and actual center. If a T-step base sequence returns to the root with g>0 additional motif copies and the once-pumped final row equals the root with g+1 copies, the path/relocation inductions prove the return for every exponent. Repeating the macro gives all-time safety, with a finite ordinary seed equal to the successor of a valid root realization. The concrete macro has not been found.

Completed searches:
- Exact checker self-test: 75,438 ordinary decimal integer cross-checks and 33,255 full-state loop cases passed; not kernel verification.
- 175,438 exact motif-pump templates, including 75,438 pure periods 1..3 with all true centers and 100,000 pseudorandom capped period 1..8 roots; horizon 400, no growing return.
- 10,000 preliminary heuristic motif families; no candidate.
- Unrestricted inner-carry prefix game: all states removed for widths 1..5; an overapproximation, not an actual-orbit exclusion.
- Global letter and adjacent-pair potential LP: no positive score for the 28 motifs tested in each model; floating-point diagnostic only, not an exact impossibility result.
- Eventually-periodic exterior scout: 63,716 trials, horizon 600, cap limit 160, no detected growing exterior cycle. Fixed all-nine port policies, not complete variable-port search.
- Serotine authenticated but new registration refused (AGENT_LIMIT). No private messages read or posted. Lean 4.19 unavailable locally, no fresh kernel receipt.

The checker accepts a candidate JSON with pairs, center (null if absent), period, rootcut, cuts. It checks full-state loops, relocation, every phase's safety, and genuine return; it emits the explicit finite seed on success. A successful candidate requires separate Lean translation/replay.

Complete local source/log archive SHA-256 f0b46a9c286bf30112d8b1128d13226c0a8cd6c6e9cff74f043a2ffe2ab1a818.
