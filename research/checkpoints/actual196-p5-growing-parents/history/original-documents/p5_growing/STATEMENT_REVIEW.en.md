# Independent statement review

Reviewer role: `/root/research_intake`, independent static specification reviewer for researcher530. Author role: `/root/lean_environment`. This role attribution binds the source identities below; it is not a cryptographic signature.

**Verdict: accepted for the stated conditional growing scope.** No specification problem was found in the raw arithmetic endpoints or canonical numeric wrapper. Review performed source inspection and comparison with the preserved original carry witnesses. Compiler and axiom evidence was read from the author's existing receipts; the reviewer executed zero Lean compiler or checker runs.

## Exact reviewed sources

| Source | Bytes | SHA256 |
| --- | ---: | --- |
| `PFiveFourFifteenNineGrowing.lean` | 8871 | `16a1a2535aeb21e62be4613c4b011e9dfa6b74673c65e6faa31b54154fe27547` |
| `PFiveFourFifteenNineCanonical.lean` | 4041 | `fb611376ec1a06abb146dd338217dfbecc3a3f015bfe8aea6c0b0ba92571e030` |

Namespace: `P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing`.

Reference identities and the initial raw review are preserved in `/workspace/scratch/2636d75f0462/p5_growing_review/intake.json` and `/workspace/scratch/2636d75f0462/p5_growing_review/raw-review.json`. Those references cover the original saved rows, their coordinate decoder, and researcher531's accepted predecessor-profile template. Existing inverse-search or rank programs were not executed.

## Raw arithmetic specification

Reviewed endpoints: `raw_growing_profile`, `profile_output`, and `raw_growing_profile_iff`.

The forward direction retains the supplied full function `q : Nat → Nat`, width `N`, `Admissible N q`, `5 ≤ N`, `z=13 ∨ z=14`, explicit growth `carry q N=1`, and all five target equations `nextColumns q N i = [5,4,15,9,z][i]`. The profile uses the actual carry functions of that same `q`; no replacement predecessor or independent fringe witness appears.

Let `c_i = carry q i` and `b_i = backCarry q N i`. Every row retains `carry q N=1`, `c_0=0`, `b_0=1`, and the following exact local classification:

| `z` | `q 0` through `q 4` | `c_1` through `c_5` | `b_1` through `b_5` |
| ---: | --- | --- | --- |
| 13 | `[14,9,5,4,9]` | `[1,1,0,0,0]` | `[0,0,0,0,0]` |
| 13 | `[14,9,5,4,18]` | `[1,1,0,0,1]` | `[0,0,0,1,β]` |
| 13 | `[14,9,5,13,18]` | `[1,1,0,1,1]` | `[0,0,1,1,β]` |
| 14 | `[14,9,5,4,9]` | `[1,1,0,0,0]` | `[0,0,0,1,1]` |

Here `β` denotes the already existing actual value `backCarry q N 5`, bounded by1. Its two-valued local allowance does not assert existence of a global completion for either value. In particular, width-dependent identities remain inherited from `backCarry q N i = carry q (N-i)`; the reflected carries are not independently chosen variables.

The arithmetic transport uses the growing-index relation with adjacent columns `q i` and `q (i-1)`, together with both actual low/reflected carry recurrences. The terminal correlations match the saved witnesses, including `b_5=0` for the `z=13,q4=9` row and `b_4=b_5=1` for the otherwise identical `z=14` source prefix.

The converse `profile_output` assumes an already supplied admissible full word satisfying the profile and proves its output prefix. The resulting iff classifies such full words exactly; it does not establish actual orbit occurrence of any row.

## Canonical numeric specification

Reviewed endpoints: `output_width_nine`, `tail_thirteen_width_ten`, and `canonical_supplied_growing_q_profile`.

The numeric wrapper retains the supplied `n,t,q,p,N,L,z`. Its predecessor is exactly `Canonical (orbit n (t-1)) q N`; its current row is exactly `Canonical (orbit n t) p L`. The explicit `1 ≤ t` hypothesis justifies the predecessor-age identity `t-1+1=t`.

Actual growth remains the explicit hypothesis `carry (columnSum q N) N=1`. The wrapper returns `GrowingProfile (columnSum q N) N z` for that same supplied predecessor, exact width equalities `N+1=L` and `nextWidth (columnSum q N) N=L`, and the complete map

```lean
∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i
```

The temporary canonical digits supplied by `representation_next` are used only to transport the computed output to the supplied `p` via canonical uniqueness. Neither supplied numeric row is replaced. Mapping is restricted to the valid output width; no equality of irrelevant infinite tails is asserted.

The stated lower bounds are `9 ≤ L`, `8 ≤ N`, and `z=13 → 10 ≤ L ∧ 9 ≤ N`. The width proof uses symmetry to exclude widths5–8; the tail13 refinement uses the evenness of a central column at width9. These are valid lower bounds, while `N+1=L` retains the exact growing relation.

## Verification evidence and unresolved scope

`raw02.json` records exit0 for the reviewed raw source, elapsed6.595492970998748s. `canonical01.json` records exit0 for the reviewed canonical source, elapsed1.5626935540058184s. Their recorded source hashes match this review. Existing axiom logs report only `propext`, `Classical.choice`, and `Quot.sound`; the two width endpoints use only `propext` and `Quot.sound`. Kernel replay, if subsequently recorded by the author, is separate from this static review.

Researcher436's pending assertion that sufficient original-orbit age forces the incoming step to grow is neither imported as a result nor silently discharged here. This classifier does not establish actual occurrence, a finite-rank exclusion, a whole-branch closure, or a decision of decimal P196. Its contribution is the exact carry-correlated classification of the same supplied predecessor once actual growth is supplied.
