# Exact renewal synthesis: reproducible models and bounded outcomes

**COMPUTED** for the recorded finite formulas, reconstructed inputs, and independent
arithmetic controls. **UNDECIDED** for a complete decimal Lychrel witness. No new Lean
theorem, all-time decimal certificate, or general nonexistence theorem is claimed.

The owner requested publication of the findings, including unresolved attempts.
The baseline mathematics and data are from commit
`9959500fc224934d808725feff52f5175b6bdf1d`. Sources, compact inputs, exact outcomes,
and reproduction commands are under
[`calculation/dynamics/renewal/model-synthesis-2026-12-21`](../../../calculation/dynamics/renewal/model-synthesis-2026-12-21).

## Four constructive targets

| Target | Exact modeled obligation | Recorded outcome |
|---|---|---|
| X07 complete renewal | Genuine ordinary additions from a repeated-block complementary-double source to a larger member, or to its complete pairword; intermediate actual-digit nonpalindrome guards | 68 literal-return formulas at two reference sizes: 21 UNSAT, 47 timeout, zero SAT. A later relaxed 72-step formula ended with exit 137 without a solver decision; the kill cause was not established. |
| Growing period-24 centres, doubled to period 48 | A finite rooted exterior emitting either `V=(5,11,8), C=(13,2,13)` or `V=(13,7,10), C=(5,16,5)`, compatible with the existing `Phi^48(P(m))=P(m+2)` centre identity | Width-40 unrestricted-root and width-88 rooted-prefix formulas for both bands: four time limits, zero decisions. |
| Scalar-nine centre with a new period-72 exterior | Complete two-carry exterior, actual overflow lag, and the primitive-eight port `01000101`, to join the stored centre and add nine nine-coefficients per side | Both one-hot SAT and bit-vector targets remained UNKNOWN at their stated limits. |
| Complete uniform-band cycle | A period-72 exterior around scalar phases `[8,16,14,10,2,4]`, clock `(10)^36`, actual normalized-digit inequality in every phase, and literal temporal return | No decimal model. Historical stronger odd-coefficient cases are separated from the current exact digit-mismatch guard. |

An UNSAT result applies only to the submitted finite formula, including its reference
sizes, collars, clock, and root restrictions. A template that starts only at larger
widths can escape the reference-size models. Time limits and process termination
give no nonexistence conclusion. A SAT reference model would still require a complete
uniform carry/insertion argument before becoming an all-time decimal certificate.

## Physical constraints and independent controls

The exterior encodings retain the lower and upper carries, normalized digits,
the leading overflow digit, and the one-place displacement of the reflected partner.
The uniform-band checker uses actual normalized digit inequality; odd pair sums are
only an optional stronger historical guard. Equality of complete pairwords determines
the next ordinary integer, so an endpoint may be matched as a whole pairword without
requiring the same arbitrary source digit split.

The scalar-nine implementation reproduced a fixed known N12 exterior, with 672 local
equations and 12 independent ordinary-decimal edge checks. Those edge controls use
separate caps and are not a single continuous returning decimal orbit. The period-48
implementation independently reproduced the known B34/W9 exterior, then rebuilt six
open birth-prefix inputs from the pinned interface BFS and checked their 288 temporal
transitions. The source lineage and exact fixture comparisons are retained.

The uniform-band model found a base-4 control with period 6, width 13, growth clock
`011001`, and scalar phases `[4,2,4,2,4,2]`. A separate integer implementation checked
two full cycles at four positive band lengths, 48 additions in total. This is a
control of the implementation, with no decimal consequence or novelty claim.

For the constant-band format, both band carries are the scalar's fixed carry. The
normalized band digit is constant, and the overflow seam condition supplies that
same digit at the shifted boundary. These finite conditions give the full pairword
edge for every positive band length. The mismatch guard protects successors: a
certificate can choose the normalized first sum as its seed, or independently
validate a selected initial realization. The present publication has no decimal
instance of that conditional argument.

The X07 five-pair safety-game implementation also passed 5,000 independent ordinary
decimal transition controls. Its empty universal safe set applies to an abstraction
allowing either unseen carry. It does not imply that every actual orbit reaches a
palindrome. The distinct quotient-ancestry kernel in another research session is not
this forward safety game and is not claimed as a new result here.

## Existing exclusions and the targets' precise scope

The later `T12NoTemplateReturn` result supersedes the old fixed-template target in
`FOCUS_SWARM`. The period-48 lane instead uses the separate centre-bearing bands in
`BandCentresClock1000T24`. The reported birth-tower theorem forces clock-1000 rooted
24-histories to be 12-periodic, whereas those target bands have period 24. Conditional
on that existing computed input, a matching rooted exterior therefore needs a larger
period; this explains the period-48 target without replaying the old census.

`MultiCounterJunction` excludes the specified p11 and three p12 neutral-wire
`BandSpec`s, including their full carry streams, at all periods. The proposed
primitive-eight port is different from the known primitive-twelve p12 streams.
Repeating both to 72 steps does not identify them. A positive model would need a new
exterior supplying the new port; this is not an attempt to attach a new cap to an
already excluded wire. The separate W0-p12 growth exclusion concerns an unbounded
protected W9 extent. A fixed finite B34-prefix restriction asserts no such growth.

The latest X07 proof says that neither specified return construction starts at the
next guarded exit after either known return. It leaves indirect compositions through
other families open. The searches here establish no stronger obstruction.

## Reproduction and verification boundary

Use Python 3 with the versions in `requirements.txt`; the two C++ utilities require
C++17. Run each lane's commands from its directory. The stored reports separate
earlier source restrictions from the final relaxed models. Time-limited outcomes can
change with hardware. The optional uniform-model CNF conversion was interrupted
before translation completed and supplies no solver outcome.

`python3 tools/verify.py --changed` is required for this publication. No Lean source
changes are included; a successful changed-file gate consequently does not constitute
a new Lean proof or replay of the unchanged repository's mathematical corpus.
