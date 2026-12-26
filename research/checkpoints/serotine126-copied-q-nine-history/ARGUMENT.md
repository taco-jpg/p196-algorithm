# Copied distinguished Q: bounded nine-predecessor search

## Target 和 scope

The target is the complete 30-column row in OBSERVED_RESULTS.json. For spacing M at least34, the new target is Q, then M-30 zero columns, then Q. This searches a different inverse history of a copied distinguished target; it does not copy the already-obstructed oldest EightAncestor row. Only M=34,35,36 were considered. No fixed-Q inverse graph or width30-32 central completion was rerun.

The folded sum of Q is226. A canonical numeral realizing Q has residue5 modulo9; the doubled target has residue1. Nine reverse-add steps multiply the numeral residue by2^9=8 modulo9, so a nine-step earlier numeral must have residue8. It is therefore not divisible by3. The prepared realizer imposes divisibility by11 by dynamic programming on paired digits 和 preserves a positive leading digit. Its odd-width center is treated explicitly. It verifies every whole folded row using BigInt arithmetic if a depth-nine leaf is found.

## Actual outcomes

No depth-nine leaf was reached in the visible runs. The initial M34 run reached20000 expanded DFS states. Its inverse enumeration also truncated one predecessor list at20000 rows. A scheduling continuation inspected the other first predecessors 和 resumed the deferred branch:24522 states in total, still with that row-list truncation. This is not a negative certificate.

Two coefficient/carry ordering variants also reached their own20000-node caps. Prescribed eleven- 和 twelve-column histories allowed some restricted searches to finish without an inverse-list cap, but those histories are only representatives supplied as search guidance. Their exhaustion is not a universal exclusion.

After releasing the earliest five guide prefixes 和 letting the actual full word determine the guide-boundary carries, the search reached eight inverse edges. In the completed part of that particular M34 run,3382 depth-one states shared oldest prefix[1,10,3,2,7,10]. These are computational dead ends observed in this run. The short arithmetic obstruction for [1,10,3] remains preliminary, not Lean-accepted. The accepted OldestSeedFoldedPrefixImageObstruction concerns a distinct 27-column prefix beginning [3,0,4,15,...]. This dataset does not establish that every inverse history has the observed [1,10,3] prefix.

A later run retained only the supplied growth clock 和 the last four coefficient prefixes. M34 reached20000 nodes without a leaf. M35 was still running at the last visible update:10302 nodes,0 leaves,0 inverse-list truncations. During the next computation call the exec runtime was replaced 和 all isolated stores vanished. Its terminal result is UNKNOWN. No full resumable stack survived.

## Correlation 和 limits

Each generated complete predecessor is symmetric, bounded by18, has a positive outer coefficient 和 an even center when its width is odd. The inherited inverse code checks its complete forward folded transition against the exact target. Guided variants test coefficient constraints before large inner lists are generated; strict guide cuts are also checked again against the actual full-row carry recurrence. The partial-guide variants release documentary guide bits, not the actual recurrence.

The files preserve both the original inverse body 和 exact textual variant patches. The supplementary DFS 和 numerical realizer were reconstructed from the visible executed calls after the runtime replacement. All variants passed JavaScript syntax construction; that is not Lean verification. The reproduction driver loads no old proof, artifact, or native process 和 runs no search implicitly.

No new mathematical nonexistence theorem, original196 occurrence, numerical witness, first-palindrome claim, Lean acceptance, or global completeness result is asserted. The missing object remains an actual nine-predecessor history of a copied full target, with an admissible canonical residue-zero earliest numeral.
