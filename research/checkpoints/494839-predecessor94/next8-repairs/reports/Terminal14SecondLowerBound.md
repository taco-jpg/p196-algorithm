# Original14 second coefficient is at least eight

Status: PROOF_REPAIRED_SOURCE_MATH_API_REVIEW_PASS_QUALIFIED_LOCAL_PASS_OFFICIAL_NATIVE_PENDING

Current source has 8 declarations: all 7 original theorem statements remain exact, with one additional private arithmetic helper and the same public endpoint.

Original caps with b in {0,80,160} imply that the second coefficient of actual14 is at least8. Actual12 head3 moves to actual13 head8, restricting actual12 second to5/14. The next actual12 output bounds actual13 second below by4. Actual13 head8, low carry1, actual14 head17 force its incoming high carry to0. The actual14 second output is then at least8. All rows, carries, the complete scalar240 cycle remain those of the original caps. Width6 follows from the accepted width theorem.

Original source: `849c89e656da1a21d35d46f5c863705cb2975450`. Independent source review: `ed8cb57131ed693fa465f44c86a4a0066993627e`. Official successor compilation, canonical kernel replay 和 endpoint axiom audit remain pending; the qualified local diagnostic below has passed. Scalar diagnostics are auxiliary finite formula checks only. No full-cap existence or P196 verdict is asserted.

## Proof-only repair after the original Next8 failure

Current source: `617a8e10c11fa40c3f8fef2dcfe43494b85959b1` (6300 bytes; SHA256 `be1cce9ecb5c44bbae7a1eb6dc8e4054c94c484ed4232b20467a611f7d07c887`).

The quotient proof now splits its actual carry into 0/1. One private two-variable arithmetic lemma proves the high-digit lower bound outside the public caps context.

The original run51837402426 recorded 1.2501560959999551 seconds for this failed source. That historical cost remains attached to the original source; it is not adopted as a successor-object cost.

The qualified local Lean4.19 diagnostic returned0 in 5.811686207001912 seconds under the unchanged 6GiB/1200-second limits. It printed only `propext`, `Classical.choice` 和 `Quot.sound`. The executable distribution provenance remains unauthenticated, so this is not official native acceptance, canonical replay or a replacement for the hosted endpoint audit. Fifty existing accepted import objects were read through isolated symlinks; no old foundation was compiled or replayed.

All original theorem types, public endpoints, imports, heartbeat/depth options 和 mathematical scope remain unchanged. Exact proof transformations and the preserved original failure are recorded in the repair packet. No whole A1/A3 or global P196 conclusion is added.

## Independent repair review

The complete four-source proof/type/API/metadata review passed: `b26303e368911c94e9ed946306400a4d545e5b83` (SHA256 `44df5429fde22221d2aa37247979225e9d57d6696e256a7f49fff38418b5cd33`). Its independent complete comparison is `fd87e45073f2400f1b83f01b083209681597d2ea`. This closes source review only; official hosted compilation, canonical replay 和 endpoint audit remain pending. All source bytes and local diagnostic records are unchanged.
