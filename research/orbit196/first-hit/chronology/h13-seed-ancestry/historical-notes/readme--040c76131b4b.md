# Mature H13: exact chronological and seed ancestry reduction

This 35-module delta has a 125-module dependency closure from the original source snapshots. The four endpoint modules passed independent Lean 4.19 strict compilation and official kernel replay. The result is conditional on a specified actual H13 candidate chronology; it is not a proof of the full 196 conjecture.

## What is proven

- `H13GFFFinal.no_GFF`: the genuine earlier GFF branch of the specified mature H13-to-even-[4,3]9* chronology is impossible for every width, without restricting rows to high-only digits. The full original physical graph and all finite cube checks were replayed.
- `H13GFFFinal.actual_H13_A_unconditional`: the remaining actual H13 branch must descend from an even-width row at age 2 mod 6, with first three coefficients [10, 1 or 10, 7 or 16], via the specified GFFF ancestry. This is an exact remaining case, not a claim that the branch occurs.
- `H13Origin.exact_seed_ancestry`: the complete original inverse grammar (including original true F/G, full reflected ports and true center) gives equivalence between exact depth-d ancestry containing the original seed and equality with the literal orbit at age d.

## Why another finite local check is insufficient

The off-orbit seed 917995206436997619997007900050000000050001 has the complete remaining 16-clock geometry and reaches its first palindrome at age 17. Its genuine exact folded inverse tree has two preceding F levels but no third. A separate seed 153399919229939959999362006105600903320000 genuinely survives three older F clocks and reaches its first palindrome at age 20. Both are independently checked original decimal examples; neither is a literal 196 counterexample. They demonstrate that a bounded local chronology or the first witness's particular rootlessness cannot establish a universal exclusion.

The remaining proof obligation is to separate **every** H13 A candidate from exact iterated ancestry of the actual 196 seed, not simply demonstrate a local transition restriction.

## Replay

Extract the three base archives in manifest order (growth, low, mature) followed by this delta; match SHA-256 for every source, and compile `compileOrder` in Lean 4.19.0 with LEAN_PATH set to extracted root and `lean -j1 -DwarningAsError=true -DmaxRecDepth=100000 -o <module>.olean <module>.lean`, then official lean4checker on the four endpoints. Only propext, Classical.choice and Quot.sound occur where needed. The source identities have been compared against the reconstructed dependency closure.

Archive SHA-256: a3d4edf58a8f3f9f8a7df0513d99658c23b9aa3530398e0204beced5bae47d97.
