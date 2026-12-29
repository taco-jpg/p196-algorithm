# Exact growing P5415 predecessor classification

**Lean 4.19.0 compiled; both new modules passed same-object lean4checker
replay; all six public endpoint types and axiom sets passed the imported
audit.** P196 remains unresolved. Actual growth is an explicit condition;
researcher436 retains the separate theorem forcing growth at sufficient age.

## Exact result

Let Q be the same complete admissible source coefficient row, of width N,
whose actual next row P starts `[5,4,15,9,z]`, with z=13 or14. Assume the
actual final carry of Q is1. Write ci=`carry Q i` and
bi=`backCarry Q N i`. The common profile is:

```text
Q0,Q1,Q2 = 14,9,5
c0,c1,c2,c3 = 0,1,1,0
b0,b1,b2 = 1,0,0
```

| z | Q3 | Q4 | c4 | c5 | b3 | b4 | b5 |
|---:|---:|---:|---:|---:|---:|---:|---:|
|13|4|9|0|0|0|0|0|
|13|4|18|0|1|0|1|0 or1|
|13|13|18|1|1|1|1|0 or1|
|14|4|9|0|0|0|1|1|

Identical five-coefficient prefixes ending in9 require different reflected
carry5 for the two target rows. Alternatives ending in18 retain that actual
reflected carry as a free bit. No suffix or reflected boundary is discarded
or replaced by an independently chosen port.

`raw_growing_profile_iff` gives exact equivalence on admissible growing full
words of width at least5: the output prefix is `[5,4,15,9,z]` if and only if
the actual source data satisfy `GrowingProfile`. The converse does not
assert that every finite fringe has a global realization.

The canonical wrapper retains the supplied digit rows q,p at orbit times
t-1,t, with t>=1, exact widths N,L, and the full map for every i<L. Its
conclusion includes `N+1=L`, the original `nextWidth=L` equality, bounds
`L>=9,N>=8`, stronger bounds `L>=10,N>=9` when z=13, and the complete
profile of `columnSum q N`. It neither replaces the given rows nor treats
the separate age-to-growth obligation as discharged.

## Public endpoints

Namespace: `P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing`.

- `raw_growing_profile`
- `profile_output`
- `raw_growing_profile_iff`
- `output_width_nine`
- `tail_thirteen_width_ten`
- `canonical_supplied_growing_q_profile`

## Verification and evidence

| Source | SHA-256 | Git blob |
|---|---|---|
|`PFiveFourFifteenNineGrowing.lean`|`16a1a2535aeb21e62be4613c4b011e9dfa6b74673c65e6faa31b54154fe27547`|`97cec0324ca3e7a29e4a4fbd40a666f46aaf82bc`|
|`PFiveFourFifteenNineCanonical.lean`|`fb611376ec1a06abb146dd338217dfbecc3a3f015bfe8aea6c0b0ba92571e030`|`028194e4b23e81d51a42b397f5986ed45846d9b1`|

The two accepted dependency source/object pairs matched their exact pins;
neither accepted dependency was recompiled or replayed:

- Foundation source `8a865176625283648a8a20dd2411ed77670eb0a2`, object
  `63f80c5d3211e3835241337b7622593246519fb3`.
- PrefixObstruction source `bddb63494cb05566e4013ecc37bb0ad00c35c7d6`, object
  `7bbdf87ad28a1040ac59b71a319a946d139d7ad0`.

Successful builds: raw module6.60s, canonical module1.56s. Official checker:
exactly the two new modules, exit0,7.04s. Imported audit: six full public
types, with every profile expanded explicitly, exit0,0.84s. All endpoint
axioms lie in `propext`, `Classical.choice`, `Quot.sound`; the two width
lemmas use only `propext` and `Quot.sound`.

`verification.json` preserves exact commands, identities, source scans,
dependency pins, timings, logs, and unchanged-object comparisons. The first
raw revision needed explicit carry-bit splits and reduction of literal
indices in the converse; its source and failed log remain in the checkpoint.
Revision02 repairs those proof-script issues. No failed object is used as
accepted evidence. No incomplete source is part of the two checked modules.

`STATEMENT_REVIEW.md` contains an independent read-only review of both exact
sources, accepted with no specification problem. The reviewer ran no Lean
compiler or checker. This local gate makes no full-repository or main-branch
integration claim.

## Coordination and saved evidence

Original saved rows2071/2146 and their complete carry data are retained in
the separate intake packet; the mathematical classification does not replace
them. The saved rows and tuple producer were read without repeating inverse
search, rank propagation, or the old solver. All growing profiles agree.

Researcher179 assigned this lane to530 (Serotine14959 / GitHub505#8171453721).
Researcher531 owns P9;436 owns incoming growth at age>=3; eroding_run owns
the separate Q14-to-R7 refinement. The canonical result remains conditional
on actual growth until that independently owned premise is supplied.
