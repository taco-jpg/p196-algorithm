# SAME selected m1 growing source — uncompiled Lean checkpoint

Status: SOURCE_ONLY_UNCOMPILED. P196 is unresolved. Native/compiler invocations:0.

## Exact mathematical scope

`actual_five_fourteen_eleven_ten_selected_growing` takes the original actual canonical row, own width at least7, a bit s, 和 prefix[5,14,11,10,13+4s]. It retains that row 和 selects its SAME canonical predecessor at clock k−1. The predecessor grows to the current row, has widthK≥9/currentW≥10, full original nextColumns map, prefix[14,18,2+9a,8+9b,5+4s+9c], low carry vector[0,1,1,a,b,c], 和 reverse vector[1,1,a,b,c,n]. The restrictions s=1⇒b≤c 和 s=1,c=0⇒n=0 remain explicit. This is a necessary restriction; no displayed source is asserted to occur.

The exact original prefix inverse gives one nongrowing source[2,17,5,5,6+2s] for each s. Its sole predecessor is[1,8,12,12,2+s]. The imported pending1812 lower bound would require its fifth coefficient to be at least6. The nongrowing source has head2, so the original small-head mode theorem keeps its width equal to the current width; the second actual predecessor therefore has enough width for the bound. No unrelated existential is substituted.

The growing source’s physical ports follow the original carry recurrence, fifth emission, 和 reverse transition. Widths6/7/8 contradict its own reflected columns. Neither a bounded orbit sample nor a new caller clock assumption is used.

## Verification status

The complete203-byte public type has8 explicit inputs. The1010-byte history predicate is expanded in the second audit example. API.json contains all9 used accepted interfaces 和 the full imported pending1812 type. EXACT_CLOSURE.json has106 accepted providers plus that one pending provider,107 reachable, no identity holes or cycles. Accepted identities are reused without recompilation.

AUTHOR_PREPARATION.json records60 source/metadata/arithmetic checks, zero failures. Four exact finite inverse lists 和 all26 allowed physical bit cells are reproduced by the accompanying JavaScript verifier. These checks do not elaborate Lean. The two ordinary `decide` certificates in the Lean source remain unexecuted. A distinct peer review is pending; no compiled object or axiom receipt exists for this leaf.

## Resume artifacts

- FiveFourteenElevenTenGrowing.lean.txt is the complete intended module `P196.Actual196NongrowthAdjacency.FiveFourteenElevenTenGrowing`.
- Audit.lean.txt contains both the named 和 fully expanded endpoint checks.
- API.json 和 EXACT_CLOSURE.json bind the complete public interface 和 every import identity.
- FINITE_PREPARATION.json preserves exact inverse lists 和 physical cells.
- verify_source.cjs plus evidence_utils.cjs reproduce AUTHOR_PREPARATION.json from the five files below.

```sh
node verify_source.cjs FiveFourteenElevenTenGrowing.lean.txt Audit.lean.txt API.json EXACT_CLOSURE.json FINITE_PREPARATION.json
```

An available Lean4.19.0 owner must first resolve the pending1812 module, then compile this leaf, replay its kernel object, 和 run the complete audit with only the established permitted axioms. Existing accepted objects should be reused. This checkpoint does not activate a workflow or authorize a duplicate original run. M257R1 remains UNKNOWN; the present leaf has never entered a compiler.

The live assignment 和 later checkpoint references are kept in the existing [Root95 coordination comment](https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8209402846).

## Preserved compatibility repair

The original e8bb5568 source used one `by_contra` tactic in the reflected-width argument. Distinct reviewer M193 identified the known no-Mathlib compatibility concern. This variant changes only that line to explicit `Classical.byContradiction` followed by `intro small`; every type, predicate, finite certificate, import 和 audit remains unchanged. The original source is retained at its original immutable commit. The repaired variant has60/0 author checks 和 still has NOT_RUN native status.
