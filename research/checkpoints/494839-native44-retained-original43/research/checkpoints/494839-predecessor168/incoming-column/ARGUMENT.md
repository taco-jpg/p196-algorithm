# Constructive clock-zero incoming-column image

## Exact result and source status

The new Std-only module proves the complete local arithmetic image for two fixed binary ports. For `l,h <= 1`, a natural output `w` has a shared witness `u,eta` satisfying

```text
u <= 18, eta <= 1,
(u + eta) / 10 = h,
(u + l) % 10 + (u + eta) % 10 = w
```

if and only if `admissible l h w`. The definition retains the three exact conditions

```text
w <= 18,
(l = 1 and h = 0) implies w != 0,
(l = 0 and h = 1) implies w != 18.
```

| Low inlet `l` | Outward high carry `h` | Exact output image |
|---|---|---|
| 0 | 0 | 0 through 18 |
| 0 | 1 | 0 through 17 |
| 1 | 0 | 1 through 18 |
| 1 | 1 | 0 through 18 |

Both new sources are `NOT_INVOKED`. The package is an authored Lean proof, complete source/API metadata, and static source checks. It does not claim successful elaboration, a kernel result, a new cap exclusion, or a new query outcome.

## Constructive witnesses

For `l = 0`, use `u = 10*h + w/2` and `eta = w%2`. Write `w = 2*q + r` with `r` binary. The excluded endpoint `h = 1,w = 18` is exactly the case that would make `u = 19`. In every permitted case the two residues are `q` and `q+r`, the quotient is `h`, and both bounds hold.

For `l = 1,w > 0`, use `u = 10*h + (w-1)/2` and `eta = (w-1)%2`. Writing `w-1 = 2*q+r` gives residue sum `2*q+1+r = w`. Here `q <= 8`, so the coefficient bound holds for either high bit. For `l = 1,w = 0`, admissibility forces `h = 1`; the exceptional witness `u = 9,eta = 1` has both residues zero and the required high quotient one.

Necessity follows from the same two normalization equations. Each residue is at most nine. With `l = 1,h = 0`, a zero sum would force `u = eta = 0`, contradicting the first residue. With `l = 0,h = 1`, a sum of eighteen would force both residues nine and hence the wrong high quotient. The written proofs use linear arithmetic with fixed quotient/remainder operations; no source-preimage census is generated or evaluated.

## Actual physical binding

`ClockZeroIncomingColumnActual.edge_incoming_column_data` projects the existing public `JointChargeSupport.edge_original_cell` theorem. It does not expose private carry lemmas or reprove the physical-cell theorem. The original `OriginalCell` low-normalization, high-normalization, and sum relations supply the bounds and both quotient equations for the same `Q,R,t,j`.

At the intended inlet, the actual values are exactly

```text
t   = b + 21,                    b in {0,80,160}
Q   = rows[b+21],                R = rows[b+22]
u   = Q[15],                     eta = H21(16)
l   = L21(15),                   h = H21(15)
w   = R[15].
```

The public `caps_phase21_fourth_extra_image` theorem requires `16 <= width`. It returns the actual coefficient and bit bounds, `(u+eta)/10 = h`, `(u+l)/10 = L21(16)`, the exact output equation, and admissibility. This covers the `width = 16` case without treating the physical high endpoint as a freely chosen carry. A second public wrapper gives the exact Boolean admissibility guard on these actual values.

The separate `caps_phase21_fourth_ports_from_third` theorem needs only `15 <= width` and binds the ports to the previous actual source/output column:

```text
H21(15) = (Q22[14] + L21(14)) % 2,
L21(15) = (Q21[14] + L21(14)) / 10.
```

It projects the same accepted cell at index 14. The parity equation follows from its two residue equations, whose reductions subtract multiples of ten, and the actual inward bit bound. Thus the added-column ports are attached to the retained third source/output occurrence, not to an independently chosen predecessor.

## Reuse and remaining application obligations

The inspected `Terminal21IncomingTwoColumnArithmetic` source `fc62dd9d1193453f4311249b62f03ebe32123223` proves necessary parity and endpoint correlations. The inspected actual source `0a3d2235fa56652fe8a2a02fc94c1c1f03c0de51` binds its fixed columns 10 and 11. Neither provides this constructive general image equivalence. They remain unchanged and are not imports of the two new modules.

The retained `PersistentThirdColumnSupport.threeOutputs` and `three_projection` describe the old three-extra computation. For a fixed saved incoming context, retain its original source extras at indices 12, 13, and 14 and its original actual low carry into that strip. Compute the new ports by the exact old low-carry recurrence and the above previous-column binding. A new local witness with `(u+eta)/10 = H21(15)` preserves the high port that the old three-column expression consumes. Consequently it does not replace that old occurrence by an independently normalized prefix.

This permits an eventual on-demand fourth-output domain with eighteen or nineteen values per retained context, without enumerating the old incoming triples again. That future query must still bind the same predecessor occurrence and retain the same `c22,c23,c24` constraints. The local witness theorem does not establish future high-carry compatibility or a full cap extension, and it does not identify the canonical witness with the actual coefficient. No fourth-column search is included here.

The new physical output is the fourth extra after twelve entries, so the query-level qualification is width at least sixteen. The original public guarded-N12 endpoint has not been strengthened silently. `Spec.Construction` already assumes width at least twenty-three, but that separate assumption is not inserted into these theorem statements.

## Coordination and provenance

The author inspected all 190 returned comments in Issue505 before claiming this direction and inspected the existing arithmetic/actual suppliers. Parent subsequently reserved the exact constructive-image and same-carry direction in the owned [coordination comment](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8075880930), anchored during checkpoint167 `bf2d7a8e1a71c11209755fc2561d60f99ba175e8`.

The actual module has only the new Std image and the existing `JointPhysical` module as direct imports. Its complete original cone contains six existing originals: `Spec`, `Tail`, `Basic`, `Paths`, `OriginalRow`, and `JointPhysical`. Their whole retained metadata records and source hashes are preserved. No original object, artifact, accepted proof execution, or native cohort was accessed or changed.

The first published actual source `7c3bdbf813c16d2edb07dcca38750df43d20b5df` already contained the necessary actual image. Its current successor adds only the explicit previous-column port theorem and its print command. The complete old source/API/status records and a two-region whole-source inverse remain in this packet. The initial static reference-copy attempt encountered a missing local Tail alias; the exact retained Tail blob was then read and copied. No mathematical source or query was invoked by either preparation step.
