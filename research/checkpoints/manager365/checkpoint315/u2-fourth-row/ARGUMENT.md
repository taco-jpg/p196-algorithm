# SAME supplied fourth-row refinement

Status: SOURCE_ONLY_UNCOMPILED. No host, native, provider or branch/ref operation.

## Exact scope

The public theorem has the same 28 arguments as the supplied-frame refinement. Its first conjunct is the complete literal old conclusion: SevenStepFrame, all seven words, all seven widths, every parameter, n0 = 1, L >= 14, the first three six-prefixes, and all thirteen prior carry cuts. No Original9 wrapper is added.

Let Q = columnSum e4 J4 and Z = columnSum e3 J3. The original fourth-row contract supplies J4 + 1 = J3, 6 <= J4, canonical e4, terminal carry 1, the complete actual growing map Q -> Z, Q3 = 7 + 9r, carry Q4 = r, and r < 2. The retained prior result supplies Z4 = 7 and Z5 = 4.

## Reflected inlet is derived

Write beta_i = carry Q (J4-i). The true reflected recurrence at i = 3 is

beta_3 = (Q3 + beta_4) / 10.

Canonical admissibility gives beta_4 <= 1. Since r <= 1 and Q3 = 7 + 9r, the quotient is r. This derives beta_3 = r independently of the redundant equality retained inside FiveTwelveGrowingPorts. That equality is not projected into the proof.

The exact Nat identity J4 - 1 - 3 = J4 - 4 is explicitly rewritten before arithmetic. Both growing cells, at indices 4 and 5, are strictly inside J4 because 6 <= J4. The target indices lie inside J3 by the same original width equality.

## Coupled cell calculation

Set x = Q4, y = Q5, lo = carry Q5, b = beta_4, bi = beta_5, nextLow = carry Q6, nextBack = beta_6. Both cells retain coefficient bound 18, every carry bound 1, the true ordinary quotient, the true reflected quotient, and the emitted-column equality.

The first emitted equality is

7 + 10(lo+r) = x + (7+9r) + r + b,

so x+b = 10lo. The quotient constraints leave:

- x=0, lo=0, b=0; or
- r=1, x=9, lo=1, b=1, bi=1.

In the first case the second emitted equality is y+bi = 4+10nextLow. Its ordinary and reflected recurrences give either y=4/nextLow=0/bi=0 or y=13/nextLow=1/bi=1.

In the second case the second equality is y=3+10nextLow. The true reflected quotient with bi=1 excludes nextLow=0, giving y=13 and nextLow=1.

This is one symbolic proof with two carry-bit splits. No inverse enumeration, finite table, width search or additional predecessor is used.

## Exact new alternatives

| e4 six-prefix | carry Q5 | beta_4 | carry Q6 | beta_5 |
| --- | ---: | ---: | ---: | ---: |
| [14,2+9p,7+9z,7+9r,0,4] | 0 | 0 | 0 | 0 |
| [14,2+9p,7+9z,7+9r,0,13] | 0 | 0 | 1 | 1 |
| r=1 and [14,2+9p,7+9z,16,9,13] | 1 | 1 | 1 | 1 |

Common new facts are beta_3=r and beta_6<=1. The final reflected cut is always the actual carry Q(J4-6), shared with the second cell. It is not replaced by an independent bounded scalar or assigned a common value. Width-dependent index coincidences remain identities of this actual carry function.

## Audit and residual

Four private growing-cell/prefix helpers are literal copies of the reviewed parent source. The new private scalar lemma and public attachment are the only new proof constructions. The full audit preserves all prior assertions and adds the complete 28-argument public theorem plus the literal six-argument FiveTwelveGrowingPorts body. Its actual inventory is 23 assertions, 151 arguments, 15 definition-body checks, and 23 axiom queries.

This is a necessary fourth-row restriction. It does not eliminate a complete frame or establish actual196 realization. All later rows and original center restrictions remain in the unchanged first conjunct.
