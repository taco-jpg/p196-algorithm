# Actual196 nine-prefix residual wrapper

Status: SOURCE_ONLY. Native executions:0. This packet contains one complete wrapper source 和 one full imported audit. It does not establish a new Lean acceptance.

## Exact result

The endpoint is
`P196.Actual196NongrowthAdjacency.OuterElevenActual196NinePrefixResidual.actual196_0001000_nine_prefix_residual`.

Every input premise is byte-identical to the original integrated029 endpoint: actual time t with1≤t, a canonical word for orbit196(t), width3≤L, the same three nongrowth carries, outer Q0=11, the same growth carry 和 three subsequent nongrowth carries, 和 Palindrome(orbit196(t+7)). No first-hit, minimality, additional time bound, or independently chosen word is introduced.

Only the second-two arm changes:

| Q1 | Retained conclusion |
|---|---|
| 0 | U0=1,U1=7,U2∈{10,11}; Q2∈[4,5,6,7,10,13,14,15,16] |
| 2 | L≥8,U0=1,U1=7,U2=15; either U3=10 with6≤U4≤9, or U3=11 with4≤U4≤8 |
| 9 | The original arm Q1=9, without an additional prefix claim |

The zero arm is byte-identical to integrated029. The nine arm is unchanged. The nine fifth-prefix pairs in the second-two arm are(10,6),(10,7),(10,8),(10,9),(11,4),(11,5),(11,6),(11,7),(11,8). These are necessary residual cases, not claims that complete histories realizing them exist.

## Same actual predecessor and time binding

The proof invokes the original integrated029 theorem directly. Only in its second-two arm, it constructs the genuine predecessor orbit196(t−1), using t−1+1=t and the existing orbit_add identity. A canonical representation of that actual predecessor is obtained by canonical_exists. The target representation is exactly the original d,L, transported through

`step (orbit 196 (t−1)) = orbit 196 t`.

The supplied palindrome at t+7 is rewritten to seven steps after orbit196(t), hence eight steps after that SAME predecessor. Both canonical consumers receive exactly the same predecessor value, predecessor digits, width, original target d,L, seven carries 和 palindrome proof.

The original canonical fourth14 exclusion removes U3=14 from integrated029's[10,11,14]. The original Neighbor endpoint then gives width8 和 its seventeen fifth cases. No incoming or rank proof is repeated.

## Exact peer91 API

The original peer91 source 和 full expanded audit were read at
`e3b62d734841f19c62f89b1f70c42b14a10f5a15`,
under `research/checkpoints/serotine91-1715-five-column-ancestry-20261224/`.

The actual all-time API is:

```lean
P196.Direct196Nongrowth.NeighborFiveActualAncestry.actual196_no_closed_five_prefix
  t d L hcan hL5 hUzero hUone hUtwo
```

Its only width premise is5≤L. It has NO time lower bound. Its conclusion excludes exactly

```lean
(U3 = 10 ∧ 1 ≤ U4 ∧ U4 ≤ 5) ∨
(U3 = 11 ∧ 9 ≤ U4 ∧ U4 ≤ 11)
```

The wrapper obtains5≤L from the SAME Neighbor conclusion8≤L. It applies the all-time API to the original actual canonical word hcan. The two range refinements then use elementary inequalities. It does not use the separate numeric_after_six theorem or introduce6≤t.

Original peer source:
- `sources/NeighborFiveActualAncestry.lean.txt`
- blob `d58744e59b21949f5e3a1b868624542d1a6e3581`
- 8479B, SHA256 `4ecbc6db52a622c7dee919083fbfcfacf880b7c41aeba0fc4a09fae1c99ad4a8`

Original peer audit:
- `audit/ActualTransportImportedAudit.lean.txt`
- blob `43dd0318306bc68b5cca89864c5b9cf729876e2b`
- 1377B, SHA256 `b26d05c32df43c025cf4c4f61f1ab85a945263bf57a31ed6576a680f7854a5e5`

## Dependency and verification status at drafting

- Integrated029 source34a3ddec72410ab01f59a0d3b7ea5edc877acd58 has a reported original native1/1 success retained at6b3e77826252ea2b23e487a397769c4bd9d2acec; its metadata-only completion is separately owned. No native work is repeated here.
- Canonical U3≠14 source999b005b46b7de418a1775178094cbfb00f499c5 has a separate active native gate. A complete terminal acceptance was not supplied to this packet.
- Neighbor physical source2002f541adefe0cb871591e1fb0f3c21c42ba5a7 has its own finite verification route; its complete acceptance remains a dependency.
- Peer91 actual ancestry sourcee3b62d734841f19c62f89b1f70c42b14a10f5a15 has a complete inspected source 和 two full audits. Its old endpoints.json covers only rank results 和 is not an acceptance receipt for this actual transport. Root has requested its fresh original acceptance.
- The new wrapper itself has native count0. Its public type matches its full imported audit; its input premises 和 zero arm match integrated029 exactly.
- All original files, accepted proofs, rank certificates, audits 和 failed logs remain untouched. No source tree, registry, verification branch, gate or issue was mutated by this source-only packet.
