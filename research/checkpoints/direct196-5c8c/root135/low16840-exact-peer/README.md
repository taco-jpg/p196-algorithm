# Exact fifth refinement: independent source/API review

Result: **PASS_SOURCE_REVIEW_NATIVE_PENDING**, with **636 passed checks, 0 failed checks, 24 substantive assessments, and no remaining candidate finding**.

The target is Root's unchanged `P196.Direct196Overflow.BSixteenEightFourZeroExactFifth`:
- source `6248280ca88f446ad2886ca2f20637487e7eb40f`;
- full2 + predicate1 audit `82244082ae3369dd7965df690fa6ac947acae8e3`;
- frozen closure plan `3cea7f015ed58b9ed0164087b3ccb63c1ea251c0`;
- original nine-payload packet `c01f18ed1ea0dbfa81a630c0efb4b8dcf82650a9`.

## Reviewed consequence

The public actual-row theorem assumes only a canonical actual196 row and the four-column head [16,8,4,0]. It preserves the entire prior LowBranchFifthsAt predicate, then strengthens the SAME retained U,V,W rows to:
- U prefix5 = [1,0,10,4,10];
- V prefix5 = [10,9,0,4,6];
- W prefix5 = [9,9,10,3+9*b,3+9*h];
- V far4 = 0.

Both b and h remain bits. The original complete maps, clocks, widths, history predicates, carries, and W low5=h remain in the predicate. This is not a False theorem or an actual-orbit existence claim.

The SAME-row join uses accepted canonical_unique at t-4 and width n. It rewrites both in-range digits forming the fifth column. Three actual NG fifth cells, with incoming low/far pairs (0,1), (1,0), (0,0), and the final far4=0 bound then force V4=6, U4=10, and the reverse carry f=0.

## Actual review evidence

`review.json` gives all 24 assessments, both complete theorem types, the complete predicate body, called API declarations, exact subject identities, and qualifications.

`review.mjs` is the independently executed checker. `inputs.json` includes every complete original packet body, both complete ancestor sources/audits, the inherited plan, both prior peer maps, and the called accepted sources. No remote input is required to rerun the static review.

`enumerate.mjs` independently enumerates the original floor/remainder carry equations. It found 16 profiles for the exact three-cell lemma and 30 for the author's four-edge diagnostic. All force the same exact fifth values. Both next far-bit values remain possible. `checks.json` preserves every actual check and every enumerated row.

The original reviewer-only schema errors are preserved in `reviewer_history.json`: one early reader error before checks and an actual 628/6 run caused by comparing six {sha,body} records to strings. The corrected checker uses exact body and SHA fields and binds both complete reused peer records; its actual result is 636/0. No candidate source changed.

## Dependency and execution boundary

The frozen graph has 139 literal accepted providers, two literal pending parents, one target, 142 nodes, and 214 project import edges. The parent sources ca0b162b and 1b198420 remain SOURCE_ONLY_UNCOMPILED. Their earlier distinct source reviews are reused explicitly; they are not native acceptances.

This review invoked no Lean compiler, proof checker, native gate, accepted-provider rebuild, accepted-provider replay, raw-object read, restoration, or ref mutation. Source/audit elaboration and actual axiom outputs remain native-stage obligations.

## Reproduction

With the listed files in one directory, run:

```sh
node reproduce.mjs
```

The reproduction wrapper is provided for convenience and was not separately executed here. The checker and enumerator were actually executed in V8; their complete selected output is `checks.json`.
