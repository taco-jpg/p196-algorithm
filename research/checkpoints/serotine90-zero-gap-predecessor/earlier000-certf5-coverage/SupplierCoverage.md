# CertF5 supplier reuse for Root179 U164

## Result and verification status

Exact source-tree inspection finds ranks for **28 of 190** Cartesian words
`[1,6,4,x,y]`, `9 ≤ x ≤ 18`, `0 ≤ y ≤ 18`.
There are 18 rank-zero, 2 rank-one, and 8 rank-four words.
The other 162 words return `none`. These are Cartesian coefficient words,
not an enumeration of feasible complete physical histories.

The accepted supplier's semantic theorem yields:
- rank-zero words cannot terminate an actual admissible history of length at least 1;
- rank-zero and rank-one words (20 cases) cannot terminate such a history of length at least 2;
- all 28 ranked words cannot terminate such a history of length at least 5.

Root's current minimal age assumption `t ≥ 2` supports the 20-case consequence,
not the full 28-case consequence. When the same U has actual age `t = T - 6`,
`T ≥ 11` suffices for all 28; `T ≥ 8` by itself does not.
A complete canonical196 transfer from the seed is needed to interpret t as actual orbit age.
A genuine two-transition local chain supports only t=2.

**Status separation:** manager599 event16595, relayed by Root, identifies the CertF5
suppliers as accepted. Their exact source APIs and data were inspected here.
The new 190 lookup results were computed in JavaScript, then independently compared
with direct node-key lookup in the same leaf. The new Lean source and complete imported
audit are **SOURCE_ONLY_UNCOMPILED**. Native invocations, supplier rebuilds,
workflow launches, and branch mutations by this child are all zero.

## Exact ranked cases

Each entry below has form `y:rank`. Every omitted y in 0..18 returns none.

| x | y:rank |
|---|---|
| 9 | none for all y |
| 10 | 0:1, 1:4, 14:0, 15:0, 16:0 |
| 11 | 14:0, 15:0, 16:0 |
| 12 | none for all y |
| 13 | none for all y |
| 14 | none for all y |
| 15 | 0:0, 1:0, 2:0, 3:0, 4:0, 9:4, 10:4, 11:4, 14:4, 15:4, 16:0, 18:0 |
| 16 | 1:0, 2:0, 3:0, 4:0, 5:0, 6:1, 7:4, 9:4 |
| 17 | none for all y |
| 18 | none for all y |

The previous local modular-compatible witness has
`U = 11493653050`, pair prefix `[1,6,4,12,8]`.
Its CertF5 lookup is **none**. Thus this supplier does not eliminate that witness prefix.
None supplies no proof of physical realizability, orbit membership, or nonpalindromicity.

## Supplier pins and public APIs

Repository: `taco-jpg/p196-algorithm`.
Source revision: `0e98ea4185081746ee1f4b7587baa9aef97dbb99`.
Toolchain at that revision: `leanprover/lean4:v4.19.0`.
The input artifact records whole-body Git/SHA256 identities for every inspected file.

- `Agent124.CertF5.ranks`: tree blob `7b891ee62f51d1cf7177d775482a92c1ff9926f0`.
- All 190 lookups descend into `leaf0009`, contained in data blob
  `2f2c7e2e55e02efc1c3f259f16606a3335d4b7d3`.
  The checked leaf declaration is `rows_leaf0009`, source
  `fdba9df694cd12906ef1e257f67784f3f3624321`.
- `Agent124.CertF5.allRows : RowsClosed 5 (R ranks)`,
  source `7602928dcf9cb2a1654fa2b3e5c69fd537f09ab6`.
- `Agent124.CertF5.short : ShortClosed 5 (R ranks)`,
  source `99cf3e1c500358f702e117d5ee4966354f7048fb`.
- `Agent124.PrefixR.actual_iterPairs_rank_R`,
  source `187ee398deddde7422de05ac3a197655e6cb774f`.

The exact useful contract is:

```lean
theorem actual_iterPairs_rank_R {k : Nat} (hk : 0 < k)
    {R : List Nat → Option Nat}
    (rows : RowsClosed k R) (short : ShortClosed k R)
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (t : Nat) {r : Nat}
    (hend : R (projectK k (iterPairs q L t).2
                         (iterPairs q L t).1) = some r) :
    t ≤ r
```

There is no palindrome or `initialWordsL` premise in this API.
It applies to one complete `iterPairs` history from one admissible starting row.
Initial width 3 is supported; `short` covers transitions before width 5.
`projectK 5 q L = wordPrefix q (min L 5)`.
For endpoint width at least 5, `projectK_long` gives the first five coefficients.
`projectK_congr` transports equality on every active index; arbitrary infinite tails
are irrelevant. Root's fourth bound supplies endpoint width at least 5 and x at least 9;
admissibility supplies x,y at most 18.

## Existing actual-orbit transfer and unresolved mapping

The already accepted Foundation blob
`8a865176625283648a8a20dd2411ed77670eb0a2` contains:

```lean
theorem OverflowCarryNormalization.iterPairs_representation
    (n : Nat) (d q : Nat → Nat) (L k : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    ∃ e, Canonical (orbit n k) e (iterPairs q L k).1 ∧
      (∀ i, i < (iterPairs q L k).1 →
        columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i)
```

The existing PrefixR/PrefixL ancestry proofs already use this representation and
`projectK_congr` to reach the abstract rank theorem. The general canonical196
consumer is607-owned; no duplicate transfer was authored here. The remaining obligation
for the Root179 lane is to reuse that consumer for the **same U row**, with its genuine
age and exact five-coefficient projection. Independent prefix edges do not constitute
such a history. The new draft accepts an exact projection equality for this reason.

## Palindrome endpoints have a different target

`Agent124.CertF5.no_196_00` through `no_196_04`, in source
`e2e7fe218470b106f7fde9e8ea0cc80dff3bde33`, exclude
`PalStartsL e.1 (orbit 196 t)` for entries from the corresponding entry tables.
`PalStartsL pre P := Palindrome P ∧ StartsL pre P`;
`StartsL` denotes leading **ordinary decimal digits**, most significant first.
The associated `ancestry_00` through `ancestry_04` give a bound of entry rank plus one
for such palindrome targets.

Those endpoints cannot be applied directly to the nonpalindromic U pair coefficient
word `[1,6,4,x,y]`. The pair coefficients can exceed 9 and do not state leading decimal
digits. `initialWordsL` and `noOverflowPre` belong to the final-step palindrome
argument, not the direct actual-history rank API. The entry tables contain four-digit
ordinary prefixes and no entry beginning `[1,6,4]`.

## New narrow draft

Module: `P196.Direct196Nongrowth.Earlier000CertF5Coverage`.

- Source: `c983c32e604f082535bea39e3b1c58795cfe3fba`.
- Complete imported audit: `a6316b13823771b68e56a30e98b9ea336c971b4f`.
- First complete freeze: `46d598214a7df3d5ba5e58c7a787a06773f31673`.

Public declarations:
`coverage_table_dimensions`, `coverage_table_matches_CertF5`, `coverage_counts`,
`covered_entries_lookup`, `covered_entries_bound`,
`ranked_U164_projection_age`, `ranked_U164_projection_excluded_after_four`,
`modular_witness_prefix_unranked`.
The complete audit applies all eight declarations with every argument and repeats their
axiom queries. The source calls the existing rank theorem with existing allRows/short;
it introduces no canonical196 transfer. Arithmetic and lookup proof scripts use
`decide +kernel`, with `omega` only for the elementary age contradiction.
There are no sorry, admit, native_decide, or custom axiom declarations.

This draft is not compiled and is not an established result. Its imported supplier
objects must be reused, not rebuilt. The Root179 branch may check this consumer when
the accepted CertF5 compiled closure and607's canonical consumer are available.

## Evidence and recovery

The inspected-input JSON preserves the exact root expression, exact leaf0009 expression,
lookup/code definitions, public API contracts, source identities, and full short/leaf
supplier declarations. The lookup-evidence JSON preserves all190 words, keys, results,
and every traversed node. The JavaScript inspector reproduces those results from the
preserved expressions and checks them against direct node lookup.

A bounded source search located the accepted Foundation representation theorem.
A historical build log at blob `2e139916b100662483c7c21dda55d23cc79f8ed9`
contains a standard-axiom report for the generic PrefixR rank theorem, but no direct
F5AllRows/Short/Final build lines. It is not evidence of a new CertF5 replay.
No broader absence claim is made from bounded searches.
