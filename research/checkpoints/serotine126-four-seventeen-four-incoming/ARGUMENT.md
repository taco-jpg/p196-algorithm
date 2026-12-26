# FourSeventeenFourIncomingProfile

Status: SOURCE_ONLY_NATIVE_PENDING. Paired source/audit: b183b619962449ab4bfe949c02631c0d3e986eb7. No independent source approval or native acceptance is asserted.

## Exact scope

The generic endpoint starts from one admissible predecessor q of width L >= 4. Its actual nextColumns prefix is [4,17,4,9+5*b], with b <= 1. It derives nongrowth, predecessor prefix [2,8,12,4+2*b], low cuts [0,0,0,1,0], 和 reflected cuts [0,0,1,0,b]. The reflected entry b is the same supplied parameter, not an independently chosen bit.

The second endpoint starts from the SAME canonical representation d of orbit 196 k, with 0 < k 和 W >= 5. It returns one canonical a of orbit 196 (k-1), at exactly width W, retaining all predecessor coefficients 和 cuts. It also retains the full in-range emitted-digit equality output(columnSum a W) i = d i 和 the full emitted-column equality nextColumns(columnSum a W) W i = columnSum d W i.

Neither endpoint asserts that this conditional prefix occurs on the orbit. Neither selects a preceding branch or proves a contradiction for the returned prefix.

## Growing case

A growing target outer coefficient 4 forces predecessor outer coefficient 13 和 low carry at depth 1 equal to 1. The exact growing second-column formula is a decimal residue plus the residue of 13 plus its actual reflected carry. Those terms are bounded by 9 和 4. Therefore the second coefficient is at most 13, contradicting 17. All carries in this argument belong to the same admissible q.

## Nongrowing cells

The private NgCell interface retains the bounded predecessor coefficient, both bounded outgoing carries, both quotient equations, 和 the integer column-emission equation. Starting with low carry 0 和 terminal carry 0, the first three cells force:

| Target column | Incoming low/high | Predecessor coefficient | Outgoing low/high |
|---|---|---:|---|
| 4 | 0,0 | 2 | 0,0 |
| 17 | 0,0 | 8 | 0,1 |
| 4 | 0,1 | 12 | 1,0 |

For b=0, the fourth target coefficient is 9, forcing predecessor coefficient 4 和 outgoing cuts 0,0. For b=1, target 14 forces predecessor coefficient 6 和 outgoing cuts 0,1. Combining these cases proves q 3 = 4+2*b 和 carry q (L-4) = b.

Each fixed cell is a symbolic arithmetic lemma over the exact NgCell equations. No broad census, numerical history search, or external solver is used.

## Actual canonical transport

The reused actual_predecessor helper supplies the genuine canonical row at k-1, its admissibility, its actual nextWidth, 和 all in-range nextColumns equalities. W >= 5 derives predecessor width L >= 4 before applying the generic theorem. Nongrowth then identifies L = W.

The accepted Foundation theorem FoldedDecimal.canonical_next_no_overflow supplies the canonical emitted digits at the same width. DecimalDigits.value_injective equates those digits with the given canonical d. This proves the added full emitted-digit equality without changing witnesses or assuming a digit split.

The successor case uses ordinary natural-number reduction for (k+1)-1. The zero case contradicts the explicit positive-time premise.

## Ownership 和 reuse

The current issue505 comments, Manager82 CURRENT50 state, 和 exact source35 blob b2801ba4938a44483750f231ac789c2c7dad72a7 were inspected. That source contains the distinct private incoming_four_seventeen_four_one endpoint for fourth coefficient 1. Its first-three-column arithmetic overlaps the present argument; this overlap is explicit. No exact supplier for tails 9/14 was found in those inspected records. This is a bounded inventory result, not a global absence claim.

Seven private declarations are copied byte-for-byte from the reviewed a19a ParentBitZero source: NgCell, ng_cell, GrowingHead, growing_head, growing_emission, same_canonical_columns, 和 actual_predecessor. PRIVATE reuse identities are recorded in OWNERSHIP_AND_REUSE.json. The new source imports Foundation only; it does not import or edit source35, a19a, or another pending producer.

Root retains the preceding NineFourteenTenNine cover. The existing deeper conditional3 work 和 the CURRENT50 residual owners remain separate. Conditional composition after the retained actual parent at t-17 can place this predecessor at t-20; no such global selection is asserted here.

## Verification status

Seventeen author structural/API checks pass, including the full two public-type/audit equalities, seven exact private reuse blocks, source axiom-command order 和 namespace placement. The paired source 和 full audit were read back completely with exact byte, SHA256 和 Git blob identities.

No Lean process, official checker, native gate, original artifact/log endpoint, custody validator, or ref mutation was invoked. Independent source review 和 native verification remain pending.
