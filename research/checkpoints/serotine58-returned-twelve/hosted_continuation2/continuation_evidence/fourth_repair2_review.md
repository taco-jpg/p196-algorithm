# Fourth literal repair2 review

**PASS — STATIC_ONE_LINE_REPAIR_REVIEW. Actual native verification remains pending.**

Inspected source: `/tmp/r58_retry_recovery/work/P196/UniformSixRelaxationProbe/ReturnedTwelveCoherentFourth.lean`;6684 bytes; SHA256 `3549f0b2c3db805578d3ccefc8bbef0609502b7ef4771fd0a55c2291f29925d4`.

Compared source: the actually attempted continuation version,6658 bytes, SHA256 `1beb657ddda8deb67d983f9e21aaef09e5623a598886272deee632587db92d0d`.

Actual diagnostic: `/tmp/r58_retry_recovery/evidence/run51658421123/logs/01_ReturnedTwelveCoherentFourth_strict_compile.log`;103253 bytes; SHA256 `ce62683bdd3e0528f499705e9c62b12b98ef735eeee71e53c7280c5fbe11cbef`.

The log reports `expected type must not contain free variables` at kernel decision. Its displayed concrete-case proposition still contains the expression `↑⟨0, hi⟩`, with analogous constructor/proof projections in the remaining cases. Thus substitution alone left the proof variable `hi` syntactically present in the expected proposition.

The complete source diff is exactly one added line:

```lean
  intro ⟨i, hi⟩
  change RowCertificate i
```

The constructor's value projection is definitionally equal to the natural number `i`; `change` therefore preserves the theorem's proposition while making that natural-number argument explicit. Subsequent case substitution gives `RowCertificate 0`, through `RowCertificate 11`. The original relation unfolding then contains closed Nat/Bool expressions; the unused bound proof may remain in the local context without occurring in the kernel-decision target.

Arrays, definitions, imports, eight endpoint statements, local instance-search option, closing-edge proof, 和 the original guard/clock semantics are unchanged. This directly addresses the actual closedness error without introducing a new axiom or weakening any statement.

The fifth source remains unchanged at dcae4378. Its existing `rw [hi]` rewrites the `i.val` argument directly to a numeral, so this constructor-proof repair does not require a fifth-source edit.

No new acceptance is inferred from the failed continuation. The original two accepted modules remain reused; this repaired fourth source still needs actual strict compilation, official same-object replay, 和 imported endpoint audit. Reviewer native executions:0; source edits:0.
