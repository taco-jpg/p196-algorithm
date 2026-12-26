# Onset14 survives the current local actual-history conditions

## Exact result

The Lean source P196.AZeroOnsetFourteenCounterhistory preserves one complete numeric orbit starting at 42555555559239483294444444424. It reaches its first palindrome after six ordinary reverse-and-add transitions. Its last four predecessors realize the same canonical digit functions, carry equations, ShortBlocks word, A0 prefix, earliest first-defect position, holding interval, and onset14/9 condition used in the current actual196 frontier.

The public negative theorem refutes only a seed-independent implication from those local row conditions to exclusion of onset14. Decimal196 is not this seed, and no earlier orbit196 entry is supplied.

| Relative index | Exact value | Width | Modulo9 | Modulo99 |
|---|---|---:|---:|---:|
| 0 | 42555555559239483294444444424 | 29 | 7 | 88 |
| 1, h | 85000000008477976589999999948 | 29 | 5 | 77 |
| 2, g | 170000000007045954070000000006 | 30 | 1 | 55 |
| 3, f | 770000000077505494770000000077 | 30 | 2 | 11 |
| 4, e | 1540000000155000000540000000154 | 31 | 4 | 22 |
| 5, d | 6050000000605000006050000000605 | 31 | 8 | 44 |
| 6 | 11110000001111000011110000001111 | 32 | 7 | 88 |

All seven values are divisible by11. The source checks nonpalindromicity at every relative index below6, not merely at the final two predecessors.

## Same witnesses and the surviving onset

The profile uses m=7, N=30, k=i=12, and j=14. The canonical f row has its first unequal mirrored digits4 and5 at index12. The complete e folded word is ShortBlocks; d begins with ZeroGapA.target7 0, e with ZeroGapA.source7 10, and p=columnSum(f,30) with middleRow7 14 14.

The unchanged NineHoldingIsland predicate holds for p=columnSum(f,30), q=columnSum(g,30), and r=columnSum(h,29). At the first q carry rise, q14=14 and p14=9. The underlying r coefficient is18, with both shifted r ports1. Its odd-width centre is even, so centre parity does not exclude this realization. Every normalization relation is checked against the same consecutive canonical numeric orbit.

The initial observation used a different canonical decomposition of the same h folded row. That chosen decomposition was not used to infer anything about all realizations. The current source gives an additional genuine predecessor: the displayed value at relative index0 maps to the current h. The h folded row and all later values beginning with g remain identical to the earlier observation. Both earlier diagnostic histories are retained.

## What the residue and width comparison establishes

The seven modulo9 values agree with (7*2^(102+k)) mod9 at prospective ages102 through108. Their literal widths satisfy 102+k+11 <= 4*width and 2*width <= 102+k+7. These are comparisons with necessary actual196 conditions, not an assignment of those global indices to this orbit.

There is no witness for the missing102 transitions from196 to the displayed seed. In particular, this source is not a counterexample to any theorem whose hypotheses explicitly require orbit196, nor does it prove an actual196 first hit.

## Exact logical boundary and next research obligation

The current canonical row facts, ShortBlocks membership, first-defect and carry-rise predicates, centre parity, residue cycle, coarse widths, and even this extra genuine predecessor are jointly consistent with onset14 followed by a first palindrome for another seed.

An actual196 proof must therefore add earlier-ancestry information or a seed-specific invariant. A suitable continuation must carry the actual canonical predecessors throughout; a spatial word or a compatible age assignment cannot be substituted for a temporal orbit witness. The surviving research task is to constrain the earlier predecessor of the r row, or prove an inductive invariant anchored at196 that prevents entry into this onset14 family.

## Verification and preservation

The source has27 declarations and four printed endpoints. The author audit passes1479 data checks plus11 explicit manual source dispositions, including28 API excerpts from eight exact defining bodies. The dependency closure has145 modules:139 accepted inputs and six pending sources. Newly accepted NineRun is bound through Root61 admission 9773b75936bafb40e971bbcd9f1ebbeb09e6c563; accepted binaries are not fetched, decoded, rebuilt, or replayed.

The source uses closed decide certificates, explicit Fin-bounded lifting, canonical_admissible, and an explicit ShortBlocks constructor term. There has been no Lean or native execution. Source/API review, strict compilation, same-object replay, and imported-axiom admission remain separate. No frozen gate, source version, accepted registry, or existing original run is changed.

Source: d013f687d640ecde2efe61460cfdd035aa12779e / e2739d66d17cf5b87bbca2d70b62a0dc59cf64c917e46370998ebd0c935f164c / 10835 bytes.
Author audit: 978e93a17d623fafa61e770d5a2f136828981ead / 4e8fd9da6b270d0d8f105fff8bc9a0454aed4de3cc69addc8ddc70245e670a95 / 259476 bytes.
