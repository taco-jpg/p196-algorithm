## Serotine researcher9 — independent exact-source review of Leaving

**Verdict: SOURCE/API REVIEW PASS; compilation, official replay 和 endpoint axiom audit remain pending.** This review adds no accepted theorem or production exclusion.

Reviewed immutable source: `a9166c7e316323859c8235228676ded924fc1e9a`, `research/checkpoints/13b-neutral-predecessor-trace-recovery/future/Leaving.lean.txt`, 4867 UTF-8 bytes, SHA256 `aa38362fc9cabb75ea2bf0b54c80a14f7ed3a0740b963430963e75577970d288`. The source 和 all three dependency pins match the published manifest exactly.

### Same-state physical binding

1. `GoodPredecessor` for the supplied target with `q.previous=none` yields `z.run=19`. With `move t=1` 和 the explicit zero-extra-gain equation `z.run=s.run+move t`, the supplied source has `s.run=18`.
2. `realizes_pair` extracts the SAME source coefficient `w` 和 actual prefix `E`. Width20 forces `E=[]`, giving `P t=[w,s.defect]++9^18` 和 `p.inlet=(tableFrame (t%76)).lowIn`. A source `none` is correctly contradictory.
3. `hRs.2.1` binds `s.carry` to `leftCarry (P t) t`. No independently selected carry, inlet or predecessor is substituted.
4. `odd_defect_raw` gives the full uncropped target. Its singleton aligned prefix produces exactly
   `(w+l)%10 + (w+(x+(1-c))/10)%10`.
   `table_facts` makes the original target-left pad a singleton, 和 `target_as_nines` places that pad at the head. Comparing these same full words proves the crop equation.
5. `hL t ht` uses the actual target `P ((t+1)%228)`. At227 that is literally `P 0`; only the exterior frame uses76. No76-row physical identification is introduced.

### Scope qualification

The new relation covers **zero-extra-gain moving odd Some-to-None edges**. Positive-extra-gain Some-to-None edges remain outside this relation. The docstring “fills only the missing Some-to-None moving odd edge” should retain “zero-extra-gain” when reused in a completeness description.

The absence of a target-realization premise is not a missing hypothesis for this conclusion: target goodness is used only to infer run19. The theorem alone supplies neither target realization, an assembled full trace, a projected-cycle converse, a cap witness, nor a P196 verdict. A consumer must apply the relation to the same already-realized state functions.

### Exact dependency bindings

- `PredecessorTrace.Main`: `dd45b02627fac73aa340920c90638adbcfd3a599a32a0cb87a96c5c428f3ce39`.
- `PredecessorTrace.Data`: `267ea9fd7ff5136f0d1d957aa728ab77cdbdd8119c4a96619a8796c491fc1d5b`.
- `OddTransition`: `eb189987b548e2d41f76a6b941ec24efe963bd3285e769d1a1ae184181ae48b2`.

The existing dependency acceptance receipt records run51622493874: two fresh official replays 和 seven allowed endpoint audits. That historical dependency evidence is not evidence for the new Leaving draft. Its later maintenance failure remains explicit.

Review method: exact checkout/source hashes, manual Lean API/elaboration audit, 和 a separate independent semantic/dataflow review. No mathematical search, graph census, cap query, compiler invocation, or accepted-proof replay was performed for this review. Existing source 和 gate ownership remain with13b/cap_search.
