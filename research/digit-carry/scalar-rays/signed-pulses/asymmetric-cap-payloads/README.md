# Signed-cap channels, contact, and asymmetric payloads

These four paper arguments and four finite checker programs come from the original `asymmetric-signed-cap-pulses` package in the frozen interval `d044830bb7f2f13ccb4d6e7464d893defe43b9ec` through `c5618937904040b9c93fa60519789bd2e1f90ee3`. Every original body is preserved exactly. This maintained guide distinguishes the hypotheses and remaining obligations of each construction.

## Papers and hypotheses

### Signed-channel overview and finite flip families

[overview--990ac2aa1c9a.md](reports/overview--990ac2aa1c9a.md)

Guard-conditional signed three-channel update and nonpalindromicity; finite two-flip and four-flip families.

**Hypotheses.** Positive integral original numeral; powers-of-ten geometry; internal magnitude and true-leading-width guards; separated Y bound for the general coefficient-uniqueness argument.

**Limit.** The next step needs its own physical guards. Coordinate exchange preserves the same numeral and consumes a bounded Q resource; it is not an indefinitely repeatable construction.

### Internal and outer contact

[contact--0d8a8128657b.md](reports/contact--0d8a8128657b.md)

Finite internal contact repair, separated overlap residual, and actual outer contact at Y=100000X^2.

**Hypotheses.** Distinct ranges k>=3, k>=6 and k>=8 for the three stated contact regimes; actual block widths and normalization conditions remain explicit.

**Limit.** The separated formula cannot be applied at the smaller outer-contact scale. The corrected contact retains an existing factor, and the final triple fails earlier guards; no new rank or all-time closure is established.

### Sparse palindromic binary payloads

[pal-binary-payload--c4c1e5ae6a9d.md](reports/pal-binary-payload--c4c1e5ae6a9d.md)

Seven original numeral rows and six transitions through nonuniform palindromic binary-payload contact.

**Hypotheses.** k>=10; binary palindrome payload with endpoint ones and successive ones at least nine positions apart; complementary palindromic caps with endpoint digits 1..8; fixed Q,P,Y,R geometry.

**Limit.** The existing R-1 factor is retained. Direct finite safety arguments replace the earlier separation argument at overlap; no recurrence, rank gain or finite-root closure is supplied.

### Unequal-time GF ancestors

[unequal-time-ancestors--6ca1f5bf8632.md](reports/unequal-time-ancestors--6ca1f5bf8632.md)

One-clock and shorter-width two-clock GF ancestors coalescing with the finite payload target.

**Hypotheses.** The same sparse palindromic payload and fixed rank; exact digit-split, cap, carry and width guards; excluded leading digit 6 for the shorter source's endpoint safety.

**Limit.** Sources reach the common target after unequal finite times at the same fixed rank. A repeatable bridge across unbounded k or R remains an explicit obligation.

These are source-qualified paper arguments with finite checker sources. They do not establish an indefinitely repeatable coordinate exchange, a rank increase, a finite-root closure, or recurrence of an actual orbit. The unequal-time ancestors retain the same fixed rank; a repeatable bridge across unbounded k or R is still required. No current Lean or kernel result is attributed to this placement.

## Prepared current reproduction paths

The following four original CommonJS programs use embedded finite data and write to standard output. Their complete source was read and parsed with V8 without invocation. They have no observed imports, external files or command-line inputs. Use Node.js with BigInt support from the repository root. These commands are prepared entry points, not evidence that the migration reran their calculations.

| Paper | Exact original checker |
| --- | --- |
| [Signed-channel overview and finite flip families](reports/overview--990ac2aa1c9a.md) | [check--cb8b27652005.cjs](reproduction/check--cb8b27652005.cjs) |
| [Internal and outer contact](reports/contact--0d8a8128657b.md) | [contact--cd51dfc89372.cjs](reproduction/contact--cd51dfc89372.cjs) |
| [Sparse palindromic binary payloads](reports/pal-binary-payload--c4c1e5ae6a9d.md) | [pal-binary-payload--09c53b703de7.cjs](reproduction/pal-binary-payload--09c53b703de7.cjs) |
| [Unequal-time GF ancestors](reports/unequal-time-ancestors--6ca1f5bf8632.md) | [unequal-time-ancestors--108f4982bd9d.cjs](reproduction/unequal-time-ancestors--108f4982bd9d.cjs) |

These pairings retain exact sibling paths and the same original introduction commits. The papers do not contain the checker filenames as literal references; the table is explicit maintained navigation.

### pal-binary-payload--09c53b703de7.cjs

Syntax-only command:

```sh
node --check research/digit-carry/scalar-rays/signed-pulses/asymmetric-cap-payloads/reproduction/pal-binary-payload--09c53b703de7.cjs
```

Original finite computation, prepared but not run by this migration:

```sh
node research/digit-carry/scalar-rays/signed-pulses/asymmetric-cap-payloads/reproduction/pal-binary-payload--09c53b703de7.cjs
```

### unequal-time-ancestors--108f4982bd9d.cjs

Syntax-only command:

```sh
node --check research/digit-carry/scalar-rays/signed-pulses/asymmetric-cap-payloads/reproduction/unequal-time-ancestors--108f4982bd9d.cjs
```

Original finite computation, prepared but not run by this migration:

```sh
node research/digit-carry/scalar-rays/signed-pulses/asymmetric-cap-payloads/reproduction/unequal-time-ancestors--108f4982bd9d.cjs
```

### check--cb8b27652005.cjs

Syntax-only command:

```sh
node --check research/digit-carry/scalar-rays/signed-pulses/asymmetric-cap-payloads/reproduction/check--cb8b27652005.cjs
```

Original finite computation, prepared but not run by this migration:

```sh
node research/digit-carry/scalar-rays/signed-pulses/asymmetric-cap-payloads/reproduction/check--cb8b27652005.cjs
```

### contact--cd51dfc89372.cjs

Syntax-only command:

```sh
node --check research/digit-carry/scalar-rays/signed-pulses/asymmetric-cap-payloads/reproduction/contact--cd51dfc89372.cjs
```

Original finite computation, prepared but not run by this migration:

```sh
node research/digit-carry/scalar-rays/signed-pulses/asymmetric-cap-payloads/reproduction/contact--cd51dfc89372.cjs
```

## Exact original companion references

The original prose retains its historical filenames. The following current paths resolve every reviewed literal paper reference without rewriting the original text:

| Citing paper | Original spelling | Exact current counterpart | Literal occurrences |
| --- | --- | --- | --- |
| [Internal and outer contact](reports/contact--0d8a8128657b.md) | `README.md` | [Signed-channel overview and finite flip families](reports/overview--990ac2aa1c9a.md) | 1 |
| [Unequal-time GF ancestors](reports/unequal-time-ancestors--6ca1f5bf8632.md) | `pal-binary-payload.md` | [Sparse palindromic binary payloads](reports/pal-binary-payload--c4c1e5ae6a9d.md) | 2 |
| [Unequal-time GF ancestors](reports/unequal-time-ancestors--6ca1f5bf8632.md) | `contact.md` | [Internal and outer contact](reports/contact--0d8a8128657b.md) | 1 |
| [Sparse palindromic binary payloads](reports/pal-binary-payload--c4c1e5ae6a9d.md) | `contact.md` | [Internal and outer contact](reports/contact--0d8a8128657b.md) | 1 |

Each target is authenticated in the citing source's introduction snapshot. Exact UTF-8 and UTF-16 occurrence offsets, source versions and commit bindings are in [REFERENCES.json](../../../../../docs/audit/subject-preservation/original-d044-c561/signed-cap-payloads/REFERENCES.json). The [original provenance](../../../../../docs/audit/subject-preservation/original-d044-c561/signed-cap-payloads/PROVENANCE.json) preserves all eight path/version records and the five used native commit records, including author and committer headers. Filenames are not used to infer later mathematical acceptance.

## Related subjects and remaining work

- [Common futures and unequal-time coalescence](../../../../dynamics/common-futures/README.md)
- [Finite return and nonlocal carry distinctions](../../../nonlocal-carry-invariants/README.md)
- [Original-commit reproduction convention](../../../../../docs/reproduction/ARCHIVED_RESEARCH.md)
- [Authoritative open problems](../../../../../docs/OPEN_PROBLEMS.md)

The current guide supplies reading and executable path closure for this standalone four-program selection. It does not close unrelated archived-program dependencies, the earlier repunit family's 81 replay obligations, any original-owner profile, or the repository's final native acceptance.
