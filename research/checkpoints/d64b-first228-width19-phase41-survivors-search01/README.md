# One new width19 First228 construction search

**Status: inert source design; no search or compiler has run.**
Case: d64b-first228-width19-phase41-survivors-search01.
Inspected main: 0ae6850990d02357db94db86282372b9fbede8d1.

## Exact objective and scope

Seek 228 independently indexed words of width19 over0..18, with every
original rec0/U20/V3 edge accepted and the actual227->0 closing edge.
The representation has229 rows and imposes Q228=Q0. Q0,Q76,Q152 are
neither equated nor required to differ. No root-mass residue is fixed.

One selected phase41 slot, index193, must start10,6,6 or14,11,11.
Other laps remain unrestricted except for original acceptance. This is a
constructive subfamily, not a claim to cover every First228 seam.
The Lean definition in SearchGoal.lean.txt is the authoritative mathematical
objective. Width19 is distinct from the old unfinished width18 predicate;
it is not based on an exclusion of width18.

The checked general theorem Rotation.rotated_first228, source
5d75cd2e548b2b242d2e7fba58ff31acabbaeb19, preserves acceptance under a
whole76-phase lap rotation. Anchoring one selected slot does not force
equal laps. A cycle meeting this family in another corresponding slot
can be rotated; this says nothing about other phase41 families or196.

## Bounded history audit

| Exact saved record | What it establishes |
|---|---|
| results/N76SeamChainWidth17.md,9e0c45683875cbe4c25ca73f4d55801d191bed19 | Original76-edge survival has no reported witness through width17; reported solver UNSAT results have no Lean UNSAT certificate. Closure was not needed for those exclusions. |
| calculation/n76_seam_chain_w17/README.md,0e56bcb31b8756e6e50f92f8828de33b0e4b9252 | Width18 D76 was unfinished after over65 CPU minutes. Width>=19 was not run in that record. |
| calculation/n76_seam_sat/README.md,a6160d8c04da355bf2d52c3ed2a45446ad412735 | Width18 has a37-edge witness failing the next edge, not a closed cycle. D38 remained unfinished/stopped. |
| results/N76CorrectedMaskUnsat.md,598ad595758a29aeb4d5abb15a0dedeb5318e3e3 | A different corrected-mask encoding reports width18 UNSAT; equivalence to original mwedgeOK was explicitly unproved. It does not settle original width18. |
| reports/N228CycleLift.md,918ae4359fab527a260d6774eeb839bb87a0290c | Checked sufficient interface from three independent seam laps to positive ordinary decimal Lychrel seeds; no seam was constructed. |
| results/N76ChargeBinaryEncoding.md,38558be94dc976211a73b05865076b0159f1c316 | A width64 representation motivated by a prior selector-table resource failure; its standalone historical manifest is absent. No completed full query is inferred. |
| results/N228MassEncoding.md,16f64e8ed07c544fabd1d31a6bb78eb3e031d6d1 | Necessary all-root mass rows, not a solver outcome. |
| f86-offline-20261224/continuation.json,3ae9713b2a20762e963f74c547a0464e13199cef | A separate cap frontier with147 registered preparations and orphan214; no accepted cap pair or First228 witness. The unavailable newer frontier was not reconstructed. |

All23 retained Root140--162 checkpoint bodies were parsed as metadata;
their string fields provided no newer solver/query receipt. Root and Dedup
reported no readily retained newer complete First228 receipt or overlapping
search owner. This is bounded novelty evidence, not an exhaustive audit
of unpublished private history. A final exact-predicate dedup check remains
appropriate if another saved ledger becomes available.

No old query, width18 job,15120-case reference validation, witness test,
or Lean proof was replayed. Different spatial-three/spatial-eight cap
families were kept separate.

## Reused encoder and direct checking

The unchanged original builder is fda3296e3677657751dd27c54a56735cff4bb186,
SHA256 cf74485ec08809f9d8b317d02a54db5b258c7e5814dbcaeb7a7b4e540bd0b17c,
9726bytes. Its one proposed call is build(19,228,closure=True,t0=0).
The provider remains python-sat Cadical153, historically
python-sat1.9.dev27/CaDiCaL1.5.3. No new generic solver is introduced.

The hand-port reference f9c5e439d719c3e6ceda9d02408b1b78d8eb494b,
SHA256157f00f5d3a727ebdbaba61658e46b9c7a3c7f358aff1029126e309223df028d,
10068bytes, is explicitly not Lean-verified. Fixture Data is
c887783d9b123447551d98269b24513e74f18bb8,10221bytes.
All three complete files are hash-bound before any future import.

The checked arbitrary-width interface is
N76Construction.accepted_iff_nextSeam, source
c613288c2fbf5291a558cf29f1ea52962d147953. The historical width18
comment in Data does not restrict that theorem.

The old CLI's model replay omits an explicit closure check and does not
print all words for closure mode. The new candidate path therefore retains
all229 rows and explicitly checks Q228=Q0, all228 DIRECT original edges,
all reduced edges, and the same-word branch equations. The complete SAT
model and CNF should also be preserved as artifacts with exact digests.

## Checked same-word cuts

Terminal37 source ce0ff97f306944fa8ceb272e6b5da5824bf1cee8 is bound to
actual outcome1c633b688caf5038cf555d72dd32730557629411 and retention
82b2d53bad915a86bc3189d8867aa7fdbf706f3c. That run checked five leaves,
11 audits and5 original-Q endpoints.

TwoValues source a15545c8a6d5010c82dfd92e145501e2cd351c64 is bound to
actual outcomeff6f1b51b10c5b2530624fdd3241518dc3a2225b and retention
52e5073073cdb4e27008ce360a19dc02cf3338f7.

| Leading selector | Q189 prefix | Q191 prefix | Q193 prefix |
|---|---|---|---|
| a6 | 8,6 | 11 | 10,6,6 |
| a8 | 8,8 | 15 | 10,6,6 |
| a9_z3 | 8,9,3 | 17,16 | 14,11,11 |
| a9_z6 | 8,9,6 | 17,12 | 14,11,11 |

For a9_z3, reverse Q189[3:] inlet0 and reverse Q191[2:] inlet0 both exit1.
For a9_z6 both exit0. These are two distinct physical suffixes.

Set F=Q189[2:], P=Q187[:-1], K=Q191[:-1], L=F[:-1], V=P[:-1].
The complete checked images are Q188=alignedP00++[10],
Q190=[2*a]++alignedF00++[4], and Q192=alignedK00++[10].
Q187=P++[5] and Q191=K++[5].
F and P have both zero-inlet exits0. K has forward0 exit0 and reverse0
exit1. Q190 forward1 exits0; Q192 forward1 exits1.

| Last F | Last P | L forward0 | V forward0 | alignedP forward0 | ([2*a]++alignedF) forward1 |
|---|---|---|---|---|---|
| 0 | 4 | 1 | 1 | 0 | 0 |
| 5 | 2 | 0 | 0 | 0 | 1 |
| 5 | 6 | 0 | 1 | 1 | 1 |

L and V reverse0 exit0. |P|=|F|+1, |V|=|F|, |F|>=2, and lastF=0
implies |F|>=3. Both complete residual window equations are checked on
a returned candidate. Every SAT carry trace is wired to the existing
coefficient variables of an explicit slice. Its binary threshold clauses
reuse the existing encoder relation; no independent tail word is invented.

## Candidate-to-Lean certificate

check_candidate.py.txt validates the dimensions, closure, original and
reduced edges, selected prefixes, exact carries, full aligned images,
both residuals and same-tail lengths. It computes a=k=2 seed value only
as a candidate. Python success is not a theorem.

emit_certificate.py.txt would produce21 source modules from an actual
candidate: one literal data module, nineteen groups of twelve closed
original-edge obligations, and a final module. Each obligation is
mwedgeOK 10 (N228Construction.edge228 Q t)=true, proved by kernel decide.
Small arithmetic case splits assemble First228.

The final theorem applies N228Construction.lychrel_from_first228 from
83c5b4afeb9da569e84adfa2c51291231124553f, then independently checks the
literal value of N76CycleLift.seed Q 2 2. No native_decide, new axiom,
sorry, or SAT-oracle acceptance is used. The generated source has not
been tested or compiled; pinned Lean4.19.0 kernel checking and axiom
audits remain mandatory.

This is auxiliary seam closure. The ordinary orbit grows and returns
to the existing parameterized family after456 steps, not to the same
integer. A certified witness would establish some ordinary decimal
Lychrel seeds. It would not establish reachability from196 or decide196.

## First proposed execution

Exactly one new solver instance and one solve; one thread;8GiB address
space;1200 CPU seconds and1200 wall seconds covering build and solve.
No width sweep, restart, automatic fallback or relaxed budget. The later
runtime release must bind the exact source and predicate before dispatch.

The source suggests roughly179000 Boolean variables, an analytic estimate
rather than a generated count or measured resource forecast. No CNF was
built. Unknown, signal, timeout and missing output must remain distinct
from UNSAT. A bare UNSAT return is exploratory evidence only for this
exact branch encoding, with no Lean exclusion claim. A SAT return remains
a candidate until the full original228 Lean certificate succeeds.
