# Distinct source/API review of the 3018610 core and a=0 continuation

Selected core: 3c9a58a9b06971dcd8228fa4a5c798704f44dbde.
Selected thin consumer: 7ba96a479c1d4178632f7a5fba9222a56cdbe78e.
Selected full audits: 942bdfa9713fee7737aa48dfbc1cfca6d661ba2a and ce0d0b65beacc652bcd4dc11fd24a2aebf70d363.
Selected dependency plan: 094a857edf8bf664f1e303d773836c9d798ae499.

The actual independent JavaScript result is 1366 passed, zero failed, with 20 substantive assessments. This is a whole-source/API review of four public theorems and three predicates. It is not a native Lean result.

Two findings were resolved by the source author: A0-TACTIC-01 replaces two unsupported tactic calls by explicit Classical.byContradiction; A0-AUDIT-02 removes a private helper accidentally included in an expanded predicate audit. All original artifacts, exact repairs and a checker-only diagnostic are preserved.

The core retains the actual three-predecessor history and proves the current sixth column at most9. The thin result retains the entire original135915/W body and establishes a=0 implies u=0 on the SAME witnesses. All a=1 alternatives remain. The combined graph has124 literal inherited providers, two pending parents, two targets,128 nodes and197 project edges. The standalone core has125 nodes and no pending parent.

## Reproduction

The complete inputs contain all selected source/audit/contract/plan texts, all13 consulted whole API sources, both original/corrected readiness artifacts, the original W plan, the exact checksum helper and the independent bounded declaration reader.

In a JavaScript environment with ordinary filesystem access, reproduction is:
```js
const fs = require("node:fs");
const input = JSON.parse(fs.readFileSync("complete_inputs.json", "utf8"));
const result = new Function("I", fs.readFileSync("check_peer.js", "utf8"))(input);
if (result.failed !== 0) throw new Error(JSON.stringify(result.checks.filter(x => !x.ok)));
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
```

The reviewer executed the same function body in V8. No host, compiler, provider object, replay, ref or native action was used. The first checker result1365/1 is historical: its single comparison expected a body where the inverse record stores a whole declaration. The exact one-word checker repair is preserved separately; candidate sources were unchanged.

The reviewer previously authored the W ancestry peer and reuses that assessment explicitly. The new source and both source/audit corrections were authored by Frontier. This packet does not claim independent authorship of the old W review, native acceptance, actual orbit occurrence or a global exclusion.
