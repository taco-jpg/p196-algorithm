# Actual196 first-hit 和 nongrowth checkpoint

P196 remains unresolved. This directory preserves new source outside the
active main build. The ordinary operation, actual seed196, physical digit
widths, complete coefficient words 和 calculated carries are retained.

## Actual ordinary-history result

`P196/Direct196Nongrowth/Actual.lean.txt` applies researcher1's complete
`Profiles` 和 `DoubleProfiles` results to the same actual ordinary orbit.
For canonical digits at time t, write q0 for the complete symmetric
digit-pair sums, q1 = nextColumns q0 L, 和 q2 = nextColumns q1 L.
Under the three actual final-carry equations c(q0,L)=c(q1,L)=c(q2,L)=0,
`three_nongrowth_palindrome_iff` proves an exact equivalence:

Palindrome at ordinary time t+3 iff every coefficient a=q0(i) satisfies
DoubleLowGuard(a,s,u), with s the sum of the two mirrored incoming carries
in q0 和 u the corresponding sum in q1. These are calculated carries of
the same words, never independently selected bits.

| a mod5 | Exact condition |
|---|---|
| 0 | Always |
| 1 | 2s+u <= 5 |
| 2 | s=0 和 u<=1 |
| 3 | Impossible |
| 4 | s=2, or s=1 和 u>=1 |

The earlier necessary all-column restriction remains available: each
original coefficient differs from3,8,13,18. A supplied occurrence of any
one of those coefficients rejects this particular three-nongrowth history.
The two-addition endpoint preserves the earlier LowSource/LowGuard result.
These statements do not assert that any required ordinary history exists,
or that every remaining actual history has been excluded.

The current Actual source compiled with Lean4.19.0, passed official
same-object lean4checker replay, 和 passed an imported audit of all four
public endpoints. Raw commands, exits, source/object hashes 和 logs are in
`verification/actual-*`. The imported endpoints use only propext,
Classical.choice 和 Quot.sound. Collection of the four upstream new-module
replay/source bindings remains explicit; this checkpoint does not claim a
canonical full-build acceptance.

## Exhaustive frontier work

`FirstHitReduction.lean.txt` preserves a least actual palindrome witness beyond
the existing finite bound110. Its same canonical source is divided into
the complete final-nongrowth low-word condition 和 the accepted reduced
nonfull-A/remaining-B overflow alternatives. Compilation is in progress.

`LastGrowthWindow.lean.txt` reuses the established
`PaperLowCenters.five_step_overflow`. It locates the most recent growth
within four preceding actual steps when the current final carry is zero,
retaining the same ordinary history 和 all subsequent nongrowth carries.
Compilation is in progress. Neither source is credited as checked merely
because this checkpoint exists.

## Exact base 和 dependency recovery

The source baseline is b22aec9e3fb24a372f956535e3ce1804ea1648ae.
The unchanged foundational source SHA256 is
ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57.
Its recovered object SHA256 is
a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4.
The original A6 archive's replay ledger accepts key
24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7;
the backing accepted run is51635700482. The archive SHA256 is
a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1.

Two attempted foundational cache rebuilds were killed with exit137 after
the runtime reset. Those logs are preserved as failed dependency recovery,
not as a failed mathematical statement. The accepted exact object was
then reused. The first target replay lacked `lean` on PATH 和 exited1;
the corrected command, on the identical target object, exited0.

Recovery requires the exact accepted A6 dependencies, the pinned
researcher1 Scalar/Profiles/Double/DoubleProfiles sources 和 their checked
objects, then these new sources. Local absolute paths in receipts identify
the execution environment; they are not portable artifact locations.

## Snapshot layout

Archived source files use `.lean.txt` so the checkpoint stays outside the
active Lean registry. For reproduction, materialize each snapshot at its
matching `.lean` module path. This suffix repair preserves every source
byte 和 source hash; compilation receipts retain their actual execution
paths.
