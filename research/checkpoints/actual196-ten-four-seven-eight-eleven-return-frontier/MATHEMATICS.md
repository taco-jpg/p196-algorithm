# TenFourSevenEightElevenReturnFrontier

Status: source only, uncompiled. Two complete public interfaces retain the same actual predecessor. This packet does not establish a closed return family.

## Exact alternatives

For an actual canonical row with columns [10,4,7,8+3*j], j <= 1, the first predecessor is either:

- Nongrowing, at the same width: [5,2,3,14+j], low carries [0,0,0,0,1], reflected carries [0,0,0,1,j].
- Growing, at width one less: [9,14,2+9*a,6+3*j+9*b], low [0,0,1,a,b], reflected [1,1,a,b,t]. All three bits are bounded. If j=1 then a<=b and t<=b. The j=1,b=0 case has fourth9 with a=t=0; it is retained.

The growing source width is at least7. At width7, b=j and t=a; at width8, t=b. These conditions use the same physical array and its carry indices.

## Nongrowing return

The same actual chain, with nested clocks rather than a new choice of witnesses, is:

[10,4,7,8+3*j] <-NG [5,2,3,14+j] <-NG [2,11,1,7] <-NG [1,5,10,13] <-G [10,4,6+9*b,7+9*c].

The first three predecessor widths equal the target width W. The oldest source has width W-1. The j bit stays in the first two reflected carry lists; it is not discarded by selecting a fresh history.

Task44's full e=1 interface supplies the oldest growing predecessor. Task49's complete high-second obstruction applies to that same canonical witness and removes only its a=1 arm. The resulting member is an earlier row of the existing low-second e=1 family. All canonical identities, Admissible proofs, growth values, nextWidth equations, full column joins, carry vectors, and strict adjacent clocks are explicit.

The third predecessor's low carry4=1 conflicts with reflected carry(W-4)=0 at W=8. Together with Task44's width lower bound, this gives W>=9 in the nongrowing arm. At W=9 the oldest growing witness satisfies t=c by the same-array carry overlap.

## Proof and provenance

Twenty-two whole private declarations are literal from current Task44 source da31eb5af689e2f2bb5d7b8b3c8467bc386f7abe. The two consumed public APIs and their complete expanded types are in DEPENDENCIES.json. Current source/API reviews are recorded separately from native acceptance, which remains pending for both suppliers.

The new scalar diagnostic ran once over only the two new implications: 456 bounded inputs,15 satisfying rows,0 counterexamples. It is not a Lean check, an orbit census, or evidence of occurrence. No old scalar or author suite was replayed.

Both full public statements have exact imported examples and axiom commands. The larger statement retains the complete smaller incoming interface byte for byte before its conditional same-history extension. No original, parser, archive, opaque, native, ref, or workflow operation was performed.
