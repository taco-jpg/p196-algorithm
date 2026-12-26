# Actual196: whole-word inverse of an overflowing palindrome predecessor

## Result and status

A new source-only module, `P196.Actual196OverflowImage`, formalizes a complete-word restriction on the two actual steps immediately before an overflowing palindrome. The result uses every physical column and the calculated carries of one genuine source. It does not assume a periodic exterior or manufacture a seed.

The source is published and read back exactly, but **independent review, compilation, same-object replay and imported axiom audit are pending**. The accompanying 52-check author audit is not an independent or formal proof certificate. No proof, orbit search, compiler, native process or project helper was invoked.

Source: Git blob `3f866e8e748f315faf8c819dc4699c22cace4e08`, SHA256 `789c52a1c34a96b2778570dff99d0d919f8a0d778484db2d126a17aace359cc3`, 16135 bytes.
Author audit: Git blob `8b68f99deafb7d97fd79699af5cebac538a11c67`, SHA256 `11a39bbf99f3d40f7a8c309d34c15320fca82f7d0f7ee82128a059883ef3b07e`, 19025 bytes.

## Exact same-orbit input

Let `d,L` be a canonical representation of the actual integer `orbit 196 k`, and put

```text
q_i = d_i + d_(L-1-i)
c_i = carry q i
w_i = nextColumns q L i.
```

Assume that `orbit 196 (k+2)` is a palindrome and that the *computed* final carry of its preceding word is one:

```lean
carry (nextColumns (columnSum d L) L)
  (nextWidth (columnSum d L) L) = 1
```

The source obtains the canonical representation of `orbit 196 (k+1)` from the existing actual representation theorem before applying the existing overflowing-palindrome criterion. Thus both steps are consecutive steps of the same ordinary196 orbit. The hypothesis is conditional; the source does not assert that such a time exists.

## Full physical classification

The complete word `w` has outer coefficient11 and every coefficient is0 or11. Its genuine predecessor necessarily has final carry0 and the same physical width:

```text
c_0 = c_1 = c_L = 0
q_0 = 5
c_(L-1) = 1.
```

At every position `i<L`, set `j=L-1-i`, `u=c_i`, `v=c_j`, `d=c_(i+1)`, `e=c_(L-i)`. These are actual carries, not free ports. The two digits are emitted from the same coefficient `q_i`. Exactly seven scalar rows remain:

| Target w_i | Source q_i | u | v | d=e | Low digit | High digit |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 0 | 9 | 1 | 1 | 1 | 0 | 0 |
| 0 | 10 | 0 | 0 | 1 | 0 | 0 |
| 11 | 5 | 0 | 1 | 0 | 5 | 6 |
| 11 | 5 | 1 | 0 | 0 | 6 | 5 |
| 11 | 15 | 0 | 1 | 1 | 5 | 6 |
| 11 | 15 | 1 | 0 | 1 | 6 | 5 |

The Lean source proves the row equations symbolically. The author audit additionally checks the76 bounded scalar inputs; that check is not an orbit computation and does not replace Lean verification.

The public `ImageRows` predicate contains only the original coefficients and their calculated carries. It contains neither the target predicate nor the target digits. The theorem `zeroEleven_preimage_iff` proves the converse as well: final carry0, source root5 and these complete source rows are equivalent to the complete0/11 target pattern.

## Spatial memory and a whole-word decoder

The equality `c_(i+1)=c_(L-i)` holds at every physical position. Applying that equality at the adjacent position identifies the high inlet of row `i` with `c_(i+2)`. Therefore, for `i+1<L`,

```text
w_i = 0  -> c_(i+2) = c_i
w_i = 11 -> c_i + c_(i+2) = 1.
```

Starting from the actual pair `(c_0,c_1)=(0,0)`, this determines the entire relevant carry memory. The new recursive definition `memory` performs only this position-by-position update. The digit at every position is then

```text
w_i = 0  -> output(q)_i = 0
w_i = 11 -> output(q)_i = 5 + c_i.
```

Consequently all digits of the actual value `orbit 196 (k+1)` lie in0,5,6, with units digit5 and leading digit6. All source coefficients lie in0,5,9,10,15. At a physical odd centre, the original admissibility parity condition reduces the source coefficient to0 or10 and the emitted digit to0. No centre boundary is discarded.

This is a **spatial recurrence in digit positions**. Its four binary states are not four ordinary orbit phases. The source does not convert it into a temporal cycle or an eight-bulk returning cap.

## New uniqueness consequence

Suppose two admissible source words of the same physical width both produce this complete target class, and their complete next coefficient words agree. The decoder gives identical output digits at every position. Their final carries are both zero, so their symmetric positional values agree. The existing `ReverseAddInverse.symmetric_value_injective` theorem then identifies the two source coefficient words.

This is uniqueness of the preceding symmetric coefficient word. It does not determine the original digit split of a canonical predecessor integer. The generic numeric inverse itself is reused, not reproved.

## Existing actual196 work checked before publication

The immutable main commit used for the comparison is `9efee64bcc5b7ff22183df860cf2d1847d2c70f4`.

- The foundation already proves the exact two palindrome-predecessor patterns and their global conjecture equivalence. Its source is `8a865176625283648a8a20dd2411ed77670eb0a2`, SHA256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`.
- The separate checked first-hit checkpoint already has the actual nonfull-A / remaining-B overflow alternatives and the last-growth nongrowth frontier. The exact `FirstHitReduction` source is `0551f3f099748949f28cbc45284078fb1386d64c`, SHA256 `e13de0fd567ab9111b38251e0f81d098f80cede41fc4c389dec2a5662df189ac`. Its existing frontier is not renamed or counted as new work.
- The inspected first-hit README, `051b21d9b66a23d32a43b33dbfd12b3a66302432`, records13 checked checkpoint modules and43 endpoints, with the remaining branches explicitly open. This note does not independently repeat that execution audit or add those objects to the current cap registry.
- The source-bound history010 criterion, `90715056360e45edf7ae1e448b9b21f4388b160b`, retains its actual three-step grammar. The new source does not reprove that clock-specific criterion.
- The common-overflow defect transport, `1b20b0ed5f53bb51f9810df22977a292c576ec46`, remains the existing common-carry/defect result. The new source instead derives its carry memory from the complete0/11 output class.

Only the foundation is an import of the new module. The other documents and sources are comparison authorities, not new proof dependencies. Bounded searches do not establish exhaustive novelty.

## Exact remaining bridge

This gives a whole-word extraction for the overflowing-palindrome branch. It supplies neither actual196 entry into the0/11 language nor a contradiction to that entry. A resolution still needs to exclude such a complete source grammar at every applicable actual time, or derive a genuine complete temporal cap certificate from that same actual history. The non-overflow all-low first-hit branch remains separate.

The earlier residue-incompatible P8 fixed-centre family is not used. This theorem starts with the literal actual196 orbit and retains the actual forward overflow. No residue filter is silently substituted for orbit membership.

The current cap exclusions therefore cannot yet consume this result as a finished reduction. In particular, a spatial carry-memory return is insufficient to invoke `ReturningRightCaps` or `First228`.

## Primary source links

- [Foundation](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Foundations/LychrelDigitSums.lean)
- [Existing actual first-hit frontier](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/FirstHitReduction.lean.txt)
- [Existing checked-frontier checkpoint](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/research/checkpoints/serotine11-first-hit/README.md)
- [Existing actual010 criterion](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/research/checkpoints/serotine26-history010/sources/P196/Direct196History010/Criterion.lean.txt)
