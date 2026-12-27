# FiveSixTwoSeventeenActualHistory: explicit six-case private repair

Status: SOURCE_ONLY_NOT_RUN. This is a proof-only successor to the source
that failed in original run 52071757814, job 161007976969, attempt 1.
Root proposed the narrow repair strategy; proof_inventory authored the
exact replacement and its conservation checks.

## Observed failure and scope

The frozen original log 208e09991a38f241b70681869f4f75ac4b0642bd
records a deterministic whnf timeout at line 56:40 under the default
200000-heartbeat limit. The compile stage returned 1 after
10.290798573000018 seconds. The subsequent unknown identifier at line
86:12 refers to the private declaration whose elaboration failed.
It is treated as a cascading diagnostic, not a reason to alter the caller.

The original endpoint is CLOSED1. This construction reads only the
already frozen Git text, not the original log endpoint or any archive,
object, or opaque part. No proof process is run.

## Exact one-span change

The private header, the preceding unfold, and every other source byte
are unchanged. Replace only

    rcases hold with h1 | h2 | h4 | h5 | h6 | h7 <;> omega

with six explicitly constructed output disjuncts. Each branch uses omega
only to establish the two small equalities for z and c. Its a, x and y
equalities are copied directly from the corresponding input conjunction.

The relation is r = 2*z + 1 + c with c<=1 over natural numbers. The
complete six input alternatives force exactly:

| Input r | z | c | Tail retained from the input |
|---|---:|---:|---|
| 1 | 0 | 0 | x=3+a, y=11+a |
| 2 | 0 | 1 | x=5+a, y=13+a |
| 4 | 1 | 1 | a=1, x=10, y=9 |
| 5 | 2 | 0 | x=11+a, y=10+a |
| 6 | 2 | 1 | x=13+a, y=12+a |
| 7 | 3 | 0 | a=0, x=15, y=14 |

The target disjunction has exactly this order. The first five branches
use the corresponding number of Or.inr wrappers followed by Or.inl;
the last branch uses five Or.inr wrappers. No bound on a is added:
all unconstrained a-dependent equalities are retained by projection.

This removes the need for omega to construct the entire six-way target
disjunction. It does not establish a measured performance improvement;
the repaired source has not been compiled.

## Conservation and audit

Baseline: 58a22daeaeaa0704c0e8c6d5a5d9073ac54110d5, 9524 bytes.
Selected successor: 012774eb460e08270afa4d263b430a4dea73fca8, 10366 bytes.
The one-span forward replacement and exact inverse both pass. Deleting
the selected old/new spans leaves 9467 identical bytes,
SHA256 7123a34da915d940cd246587961686c903fef1cab2d94ac97e2c33cdc286d2ad.

All definitions, all private headers, all other private proofs, both
public proof bodies, their full5/full8 types, ordered applications and
qualified axiom queries remain unchanged. The complete audit remains
8d749e852e1e3ff61a22f7336896f9bee1e2d303. Imports, autoImplicit=false, Elab.async=false and all
resource settings are literal. No new axiom, placeholder, native_decide,
or heartbeat override is introduced.

The original second scalar upper-bound case split in
seventeen_third_rows remains unchanged. This repair addresses only the
observed failing finite_seventeen_cases declaration.

Independent source review and authentic native verification remain
separate. This artifact does not select a new runner, descriptor,
candidate, branch, workflow, provider, or admission.
