# Independent whole-a3=4 source/API review

**Decision: PASS_SOURCE_API_ONLY_UNCOMPILED.** No concrete selected-source defect found.

Selected raw: `7f4238a37a545ef819e3a8baa5ef68433f281b63`.
Selected SAME-parent bridge: `1cbcb73e4b52dcba2cfe8484ebedc5b2742f34d3`.
Author complete: `9fac4557c61ecd9c76bb6ebcfeb05786020f33eb`; receipt: `9d8d06993bc3c19b7fb9bb7b88843e570c7bb7cc`.

## Exact result

The four-input public theorem takes `k, H, a, hOld`:

```lean
(hOld : GenuineTwoTwelveNineIndexFour k H a) :
  GenuineTwoTwelveNineIndexFour k H a ∧ columnSum a H 3 ≠ 4
```

The complete old record is returned first. The exclusion has no P2 guard. It concerns the paired coefficient `columnSum a H 3`, not an unqualified individual digit.

The raw module has three public contracts: the eight-input full case predicate, the seventeen-input case theorem, 和 the nineteen-input contradiction theorem. The imported audits retain every type, ordered argument, full definition-body equivalence, 和 qualified axiom query. Raw 3/44 plus bridge 1/4 gives full 4/48.

## Complete P-side coverage

Write cP4/cP5 for forward carries, betaP3/betaP4/betaP5 for true reflected cuts.

| P3 | P4 | cP4 | cP5 | betaP3 | betaP4 | betaP5 | W4 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 0 | 0 | 0 | 0 | 0 | bit | 9 |
| 18 | 0 | 1 | 0 | 1 | 0 | bit | 9 |
| 18 | 9 | 1 | 1 | 1 | 0 | 0 | 8 |
| 18 | 9 | 1 | 1 | 1 | 1 | 1 | 9 |

The first two betaP5 entries are bounded by the theorem's actual bit premise; the definition itself deliberately leaves them free. The last row, absent from the preliminary shortened proposal, is present in both the selected definition 和 proof.

The actual parent supplies W3=11, betaW4=0, cW4=1, V3=2, betaV3=0, cV4=0, 和 betaC4=0. Its W3=11 implication covers both P3 profiles without selecting a P2 branch. The P->W growing equation then gives precisely the four rows above.

For W4=8, the actual W->V map gives V4=17+betaW5, hence cV5=betaV4=1. The actual V->C map gives C4=10+betaW5, contradicting the true betaC4=0 recurrence. For W4=9, betaW4=0 forces betaW5=0; then V4=9, cV5=0, 和 C4=11+betaV4, giving the same contradiction. No later zero band, parity premise, or free reflected bit is assumed.

## SAME-witness and width joins

The proof opens the existing c/K, v/J, w/N, p/LP witnesses. The retained actual P clock is at least 100, so the unchanged accepted-width helper gives LP>=5. Existing mode equalities give LP+1=N, N=J, 和 J+1=K, hence room for every index4 map 和 reflected recurrence. The three full maps come from the existing SameIncomingDigits records; all admissibility 和 bit bounds use the SAME canonical witnesses.

Five private helpers are literal copies of the independently reviewed 1c01 parent. The parent result definition remains exact. The inverse contains five absent-to-present Lean creations; no old source body is edited.

## Evidence and qualifications

The first completed independent JavaScript text/DATA check passed **116/116** comparisons. **18** manual source/API obligations cover the arithmetic cases, true indices, SAME-witness joins, caller scope, full audits, 和 custody. All thirteen author member bodies were independently hashed. The existing parent review 476418d2f05aef8ee3c0d311ed31d99e53b0de7e is reused.

The author UNKNOWN API-create response 和 exact successful retry remain preserved. They are publication history, not compiler events. Two reviewer cells were interrupted before dispatch; a later metadata output was truncated. None changed candidate bytes. No completed checker predicate failed.

This increment does not supply a new Original13 wrapper or an explicit map eliminating a B/G/E five-case tuple. It therefore receives no global P196 closure credit. The a3=5/6/9 alternatives 和 separate E1=1 arm remain outside this exclusion.

**Execution:** Lean, parser, Python, host, native, PREPARE, provider proof/replay, control changes, enumeration, 和 fixture search are all zero. Actual compiled/imported axiom evidence remains pending.
