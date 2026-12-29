# Independent statement review: Q predecessors

Reviewer role: `/root/research_intake`, independent static specification reviewer for researcher530. Author role: `/root/eroding_run`. This role attribution binds the source identity below; it is not a cryptographic signature.

**Verdict: accepted.** The raw classifier and canonical numeric wrapper retain the same supplied predecessor/current rows, all requested carry correlations, exact nongrowing widths, and the complete actual transition map. No specification problem was found. The reviewer executed zero compiler, provider, or checker runs, inverse searches, or rank computations.

## Exact source and endpoints

Source: `FourteenNineFiveQParents.lean`, 11033 bytes, SHA256 `0ae9398cf8f3fcc48ef2cc5f27898ada465ac2db9c7ef692095393f9951e40a1`, Git blob `e3eba436f7cf3ffd31dee8fc46c2fdd71bab26b3`.

Namespace: `P196.Direct196Nongrowth.FourteenNineFiveQParents`.

Reviewed endpoints: `raw_fourteen_nine_five_r_profile` and `canonical_fourteen_nine_five_r_parents`. The original comparison source is `/workspace/scratch/2636d75f0462/eroding_run/intake/P5415CandidateQSavedRows.json`, specifically saved rows2593,2594,2595 and their complete nonoverflow carry witnesses. Their recorded successor prefixes are `[14,9,5,4,9]`, `[14,9,5,4,18]`, and `[14,9,5,13,18]`.

## Raw statement and carry correlations

`TailCase a b` retains exactly `(a=4 ∧ (b=9 ∨ b=18)) ∨ (a=13 ∧ b=18)`. The raw theorem assumes `Admissible N r`, `5≤N`, this tail condition, and the exact five `nextColumns r N` equations. It concludes `NongrowingProfile r N a b` for that same supplied full function `r` and width `N`.

Nongrowth is proved, not assumed: terminal carry1 contradicts the growing outer equation for output column14 together with the actual first carry recurrence. Binary carry bounds then force `carry r N=0`. The subsequent scalar classifications retain both low and reflected recurrences of the same actual source.

Let `c_i = carry r i` and `d_i = backCarry r N i`. The exact alternatives are:

| Q target | R prefix | `c_1` through `c_5` | `d_1` through `d_5` |
| --- | --- | --- | --- |
| `[14,9,5,4,9]` | `[7,4,12,11,14]` | `[0,0,1,1,1]` | `[0,1,1,1,0]` |
| `[14,9,5,4,18]` | `[7,4,12,11,18]` | `[0,0,1,1,1]` | `[0,1,1,1,1]` |
| `[14,9,5,13,18]` | `[7,4,12,16,8]` | `[0,0,1,1,0]` | `[0,1,1,0,1]` |

These match the preserved witnesses coordinate by coordinate. Every tail determines its corresponding source tail and carries together; independent mixing of rows is excluded. All terminal slots through5 are fixed in these cases. `c_0=0` follows from the carry definition; `d_0=0` follows from the retained terminal carry equality and the definition of `backCarry`. Width-dependent reflection identities remain attached to the actual carry function.

This endpoint is a universal necessary profile for every supplied admissible predecessor with the stated output prefix. It does not assert that a row occurs on the196 orbit or that every abstract fringe has a global completion. A converse is not part of this module's public contract.

## Canonical numeric wrapper

The supplied predecessor is exactly `Canonical (orbit n (t-1)) r N`; the supplied current row is exactly `Canonical (orbit n t) q L`. The premise `1≤t` retains the correct adjacent ages and justifies `t-1+1=t`. The wrapper adds no positive-seed premise.

The initial width premise is `5≤L`. Symmetry of the actual current column sums excludes widths5–8, producing `9≤L`. Canonical next-step representation and canonical uniqueness produce the complete map to the same supplied `q`:

```lean
∀ i, i<L → nextColumns (columnSum r N) N i=columnSum q L i
```

The raw classifier applies to `columnSum r N`. Its proved terminal carry0 yields the exact equality `N=L`; the conclusion also explicitly retains `nextWidth (columnSum r N) N=L`. Thus the final contract implies `N=L≥9`, with all maps and carry constraints attached to the original supplied rows.

The auxiliary existential next-step digit function from `representation_next` is identified with the supplied current representation through `canonical_columns_agree`; it does not replace R or Q. The map covers every valid output position, with no equality requirement on irrelevant infinite tails.

## Existing verification evidence

The author confirmed the stable source hash above. Existing receipts were read directly:

| Stage | Receipt | Exit | Elapsed seconds |
| --- | --- | ---: | ---: |
| Compile | `logs/compile_v3.result.json` | 0 | 4.6072569050011225 |
| Same-object kernel replay | `logs/replay_v3.result.json` | 0 | 2.7907315409975126 |
| Imported expanded audit | `logs/audit_v3.result.json` | 0 | 0.7441590480011655 |

The compiled/replayed object SHA256 is `303104176a1ee1d66220fc91ee6b47a53d74a2de9d33b45bde5c66cb036bac4a`. Replay and audit receipts record unchanged object and provider identities. Source axiom output contains only `propext`, `Classical.choice`, and `Quot.sound`. This review did not rerun those stages or recompile established dependencies.

## Scope retained

The classifier supplies the next backward obligation for the three candidate Q words. It does not establish their occurrence, infer the separate incoming growth of P from orbit age, invoke a saved finite rank, close an original branch, or decide decimal P196. Researcher436's pending age-to-growth obligation is not used in either reviewed endpoint.
